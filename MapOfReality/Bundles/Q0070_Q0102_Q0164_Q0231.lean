import Mathlib

/-!
# Quantum channels, Knill-Laflamme conditions, the Mandelstam-Tamm bound, barrier tunneling

Four topics, one section and one flagship theorem each. Every result below is a Lean theorem
from the stated hypotheses; the file uses Mathlib only.

## Q-0164 (namespace `W23Q0164`, flagship `Q0164_quantum_channels_kraus_stinespring_complete`)
Catalog statement: "Derive completely positive trace-preserving maps as the general physical
processes and their Kraus representation."
Setting: `H₁`, `H₂` arbitrary finite-dimensional complex inner product spaces; a process is a
`ℂ`-linear map `Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)`. Complete positivity (`IsCP`): for every
`k : ℕ`, the blockwise map `[X a b] ↦ [Φ (X a b)]` on `k × k` block operators (`id_k ⊗ Φ`)
preserves positivity (`BlockPos`); `isCP_iff` extends this to every finite ancilla index type.
Results: Choi's theorem (CP iff the Choi operator `[Φ (|b i⟩⟨b j|)]` is positive iff a Kraus form
with `dim H₁ · dim H₂` operators exists iff an environment form `Tr_E (V · V†)` with
`V : H₁ → H₂ ⊗ ℂ^(d₁ d₂)` exists), independence of the orthonormal basis, trace preservation iff
`Σ K_a† K_a = 1` iff `V† V = 1` iff `Tr_{H₂} C_Φ = 1`, the partial trace over Mathlib's tensor
product `H₂ ⊗[ℂ] E` (`E` finite-dimensional) with a basis-independence proof, unitary freedom of
Kraus operators (both directions), physical processes (for every `k`, `id_k ⊗ Φ` maps states of the
system plus a `k`-level ancilla to states) are exactly the CPTP maps, every joint unitary step of
system and finite-dimensional surroundings that start unjoined in a unit state is CPTP and every
CPTP map on `End H₁` is such a step, and the transpose map in an orthonormal basis with two distinct
indices (`dim H₁ ≥ 2`) is positive but not completely positive.

## Q-0231 (namespace `W23Q0231`, flagship `Q0231_knill_laflamme_qec_conditions_complete`)
Catalog statement: "Derive the Knill-Laflamme conditions under which a code corrects a set of
errors."
Setting: `H` an arbitrary finite-dimensional complex inner product space, a code subspace `C ≠ ⊥`
with orthogonal projection `P`, an arbitrary finite family of noise operators `E a` (noise channel
`ρ ↦ Σ_a E_a ρ E_a†`, not assumed trace preserving). Results: some CPTP recovery `R` (no Kraus form
assumed) and constant `c` with `R (Σ_a E_a ρ E_a†) = c ρ` for every `ρ` with `P ρ P = ρ` exist iff
`P E_a† E_b P = α a b P` for a matrix `α`; such `α` is positive semidefinite; a recovery constructed
in the proof of `kl_sufficiency` gives `c = tr α`, every trace-preserving recovery has
`c = tr α`, and `c = 1` when `P (Σ_a E_a† E_a) P = P`. Example: the three-qubit bit-flip code
`span {|000⟩, |111⟩}` corrects `{I, X₁, X₂, X₃}` exactly for every probability weighting.

## Q-0102 (namespace `W23Q0102`, flagship `Q0102_mandelstam_tamm_energy_time_complete`)
Catalog statement: "Derive the Mandelstam-Tamm bound on the time a state takes to evolve to an
orthogonal state in terms of its energy spread."
Setting: ANY complex inner product space (no completeness, no finite dimension), ANY map
`Hop : H → H` (no linearity or boundedness) that is symmetric along the solution, ANY solution of
`i ħ ψ' = Hop ψ` with `ħ > 0` and `‖ψ 0‖ = 1`. Results: conservation of the norm, the mean energy
and the energy spread `ΔE`; the differential bound on the survival probability; `cos (ΔE |t|/ħ) ≤
‖⟪ψ 0, ψ t⟫‖` for `ΔE |t|/ħ ≤ π/2` and `arccos ‖⟪ψ 0, ψ t⟫‖ ≤ ΔE |t|/ħ` for all `t`;
orthogonality at `T` forces `ΔE > 0` and `|T| ≥ π ħ/(2 ΔE)`; the rate bound
`|d⟨A⟩/dt| ≤ (2/ħ) ΔE ΔA` for bounded symmetric observables; exact attainment by the balanced
two-level superposition (`IsLeast`).

## Q-0070 (namespace `W23Q0070`, flagship `Q0070_rectangular_barrier_tunneling_complete`)
Catalog statement: "Derive the transmission probability through a rectangular barrier and its
exponential decrease with width."
Setting: all `m, ħ, V₀, L, E > 0`; scattering solutions are C¹ functions on `ℝ` solving the
stationary equation off `0` and `L`, with incident plus reflected wave on the left and transmitted
wave on the right. Results: existence and uniqueness, closed-form amplitudes, `|r|² + |t|² = 1`,
the three regimes `E < V₀`, `E = V₀`, `E > V₀` with exact transmission formulas, two-sided
exponential bounds, the asymptotic ratio and `-(log T)/L → 2κ`, strict decrease in the width (all
for `E < V₀`), continuity at `E = V₀`, and for `E > V₀` the resonances `T = 1` iff `q L = n π` with
`n ≥ 1` natural. For `E < V₀`, the bound `T ≤ (16 E (V₀ - E)/V₀²) e^{-2κL}` holds for every width
`L > 0` iff `V₀² ≤ 8 E (V₀ - E)`; an explicit parameter set where it fails is proved
(`regime1_counterexample`).
-/

namespace W23Q0164

open scoped InnerProductSpace ComplexOrder TensorProduct
open LinearMap (adjoint)

universe u v w

/-! ## Block operators, positivity, rank-one maps -/

section General

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Positivity of a block operator `X = [X a b]` acting on `k → E`, `v ↦ (a ↦ Σ_b X a b (v b))`:
`0 ≤ Σ_{a,b} ⟪v a, X a b (v b)⟫` for every `v : k → E`, in the order of `ℂ` (the sum is real and
nonnegative). For `k` a single index this is ordinary positivity (`blockPos_unique_iff`). -/
def BlockPos {k : Type*} [Fintype k] (X : k → k → (E →ₗ[ℂ] E)) : Prop :=
  ∀ v : k → E, 0 ≤ ∑ a, ∑ b, ⟪v a, X a b (v b)⟫_ℂ

/-- Rank-one map `|x⟩⟨y| : E → F`, `z ↦ ⟪y, z⟫ x`. -/
def ketbra (x : F) (y : E) : E →ₗ[ℂ] F := (innerₛₗ ℂ y).smulRight x

@[simp] theorem ketbra_apply (x : F) (y z : E) : ketbra x y z = ⟪y, z⟫_ℂ • x := by
  simp [ketbra]

theorem sum_comp_lin {ι : Type*} (s : Finset ι) (f : ι → (F →ₗ[ℂ] G)) (g : E →ₗ[ℂ] F) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x; simp [LinearMap.sum_apply]

theorem comp_sum_lin {ι : Type*} (s : Finset ι) (g : F →ₗ[ℂ] G) (f : ι → (E →ₗ[ℂ] F)) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i := by
  ext x; simp [LinearMap.sum_apply]

theorem comp_ketbra (A : F →ₗ[ℂ] G) (x : F) (y : E) : A ∘ₗ ketbra x y = ketbra (A x) y := by
  ext z; simp

theorem ketbra_comp [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] (x : F) (y : E)
    (A : G →ₗ[ℂ] E) : ketbra x y ∘ₗ A = ketbra x (adjoint A y) := by
  ext z
  simp [LinearMap.adjoint_inner_left]

/-- Reindexing a block operator along a bijection preserves block positivity. -/
theorem BlockPos.reindex {k l : Type*} [Fintype k] [Fintype l] (e : l ≃ k)
    {X : k → k → (E →ₗ[ℂ] E)} (h : BlockPos X) : BlockPos (fun a b => X (e a) (e b)) := by
  intro v
  have := h (fun a => v (e.symm a))
  rw [← e.sum_comp] at this
  simp_rw [← e.sum_comp (fun b => ⟪v (e.symm (e _)), X (e _) b (v (e.symm b))⟫_ℂ)] at this
  simpa using this

theorem blockPos_reindex_iff {k l : Type*} [Fintype k] [Fintype l] (e : l ≃ k)
    (X : k → k → (E →ₗ[ℂ] E)) : BlockPos (fun a b => X (e a) (e b)) ↔ BlockPos X := by
  constructor
  · intro h
    have := h.reindex e.symm
    simpa using this
  · exact fun h => h.reindex e

/-- For a single block, block positivity is ordinary positivity of the operator. -/
theorem blockPos_unique_iff {k : Type*} [Fintype k] [Unique k] (T : E →ₗ[ℂ] E) :
    BlockPos (fun _ _ : k => T) ↔ ∀ x, 0 ≤ ⟪x, T x⟫_ℂ := by
  constructor
  · intro h x
    have := h (fun _ => x)
    simpa using this
  · intro h v
    simpa using h (v default)

/-- In the order of `ℂ`, `0 ≤ ⟪x, T x⟫` for all `x` is Mathlib's `LinearMap.IsPositive`. -/
theorem nonneg_inner_iff_isPositive (T : E →ₗ[ℂ] E) :
    (∀ x, 0 ≤ ⟪x, T x⟫_ℂ) ↔ T.IsPositive := by
  rw [LinearMap.isPositive_iff_complex]
  constructor
  · intro h x
    have hz := Complex.nonneg_iff.mp (h x)
    have e : ⟪T x, x⟫_ℂ = (starRingEnd ℂ) ⟪x, T x⟫_ℂ := (inner_conj_symm _ _).symm
    rw [e, RCLike.re_to_complex, Complex.conj_re]
    refine ⟨?_, hz.1⟩
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.conj_re]
    · simp only [Complex.ofReal_im, Complex.conj_im]
      linarith [hz.2]
  · intro h x
    obtain ⟨h1, h2⟩ := h x
    rw [← inner_conj_symm, ← h1]
    simp only [Complex.conj_ofReal]
    exact_mod_cast h2

end General

/-! ## Superoperators: complete positivity, trace preservation, Choi operator, Kraus maps -/

section Channels

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- `Φ` is completely positive: for EVERY `k : ℕ`, `id_k ⊗ Φ` (acting blockwise on `k × k` block
operators, `[X a b] ↦ [Φ (X a b)]`) sends positive block operators to positive block operators. -/
def IsCP (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : Prop :=
  ∀ (k : ℕ) (X : Fin k → Fin k → (H₁ →ₗ[ℂ] H₁)), BlockPos X → BlockPos (fun a b => Φ (X a b))

/-- `Φ` is trace preserving: `tr (Φ X) = tr X` for every `X`. -/
def IsTP (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : Prop :=
  ∀ X, LinearMap.trace ℂ H₂ (Φ X) = LinearMap.trace ℂ H₁ X

/-- Choi operator of `Φ` in an orthonormal basis `b` of `H₁`, as the block operator on `ι → H₂` with
blocks `Φ (|b i⟩⟨b j|)`: `C_Φ = Σ_{i,j} |b i⟩⟨b j| ⊗ Φ (|b i⟩⟨b j|)`. -/
noncomputable def choi {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : ι → ι → (H₂ →ₗ[ℂ] H₂) :=
  fun i j => Φ (ketbra (b i) (b j))

/-- The Kraus map `X ↦ Σ_a K_a X K_a†` as a linear map. -/
noncomputable def krausMap {κ : Type*} [Fintype κ] (K : κ → (H₁ →ₗ[ℂ] H₂)) :
    (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂) where
  toFun X := ∑ a, K a ∘ₗ X ∘ₗ adjoint (K a)
  map_add' X Y := by
    simp only [LinearMap.comp_add, LinearMap.add_comp, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, Finset.smul_sum, RingHom.id_apply]

theorem krausMap_apply {κ : Type*} [Fintype κ] (K : κ → (H₁ →ₗ[ℂ] H₂)) (X : H₁ →ₗ[ℂ] H₁) :
    krausMap K X = ∑ a, K a ∘ₗ X ∘ₗ adjoint (K a) := rfl

theorem adjoint_ketbra (x : H₂) (y : H₁) : adjoint (ketbra x y) = ketbra y x := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro z w
  simp [inner_smul_left, inner_smul_right, mul_comm]

theorem conj_ketbra (K : H₁ →ₗ[ℂ] H₂) (x y : H₁) :
    K ∘ₗ ketbra x y ∘ₗ adjoint K = ketbra (K x) (K y) := by
  rw [← LinearMap.comp_assoc, comp_ketbra, ketbra_comp, LinearMap.adjoint_adjoint]

/-- Every Kraus map is completely positive. -/
theorem krausMap_isCP {κ : Type*} [Fintype κ] (K : κ → (H₁ →ₗ[ℂ] H₂)) : IsCP (krausMap K) := by
  intro k X hX v
  have e : ∀ a b, ⟪v a, krausMap K (X a b) (v b)⟫_ℂ =
      ∑ r, ⟪adjoint (K r) (v a), X a b (adjoint (K r) (v b))⟫_ℂ := by
    intro a b
    rw [krausMap_apply, LinearMap.sum_apply, inner_sum]
    congr 1; funext r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  simp_rw [e]
  have hswap : ∀ (f : Fin k → Fin k → κ → ℂ),
      ∑ a, ∑ b, ∑ r, f a b r = ∑ r, ∑ a, ∑ b, f a b r := by
    intro f
    calc ∑ a, ∑ b, ∑ r, f a b r = ∑ a, ∑ r, ∑ b, f a b r :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ r, ∑ a, ∑ b, f a b r := Finset.sum_comm
  rw [hswap]
  apply Finset.sum_nonneg
  intro r _
  exact hX (fun a => adjoint (K r) (v a))

end Channels

/-! ## Expansion in rank-one maps; complete positivity for every finite ancilla -/

section Expansion

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {ι : Type*} [Fintype ι]

/-- Every operator is `X = Σ_{i,j} ⟪b i, X (b j)⟫ |b i⟩⟨b j|` in an orthonormal basis `b`. -/
theorem op_expansion (b : OrthonormalBasis ι ℂ H₁) (X : H₁ →ₗ[ℂ] H₁) :
    X = ∑ i, ∑ j, ⟪b i, X (b j)⟫_ℂ • ketbra (b i) (b j) := by
  ext z
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, ketbra_apply, smul_smul]
  have h : ∀ i, ∑ j, ⟪b i, X (b j)⟫_ℂ * ⟪b j, z⟫_ℂ = ⟪b i, X z⟫_ℂ := by
    intro i
    conv_rhs => rw [← b.sum_repr' z]
    rw [map_sum, inner_sum]
    congr 1; funext j
    rw [map_smul, inner_smul_right, mul_comm]
  simp_rw [← Finset.sum_smul, h]
  exact (b.sum_repr' (X z)).symm

/-- Two linear maps out of `H₁ →ₗ[ℂ] H₁` that agree on every `|b i⟩⟨b j|` are equal. -/
theorem agree_on_ketbra {M : Type*} [AddCommGroup M] [Module ℂ M] (b : OrthonormalBasis ι ℂ H₁)
    {F G : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] M} (h : ∀ i j, F (ketbra (b i) (b j)) = G (ketbra (b i) (b j))) :
    F = G := by
  ext X
  rw [op_expansion b X]
  simp only [map_sum, map_smul, h]

/-- The block operator `[|x i⟩⟨x j|]` is positive, for any family `x : ι → H₁`. -/
theorem blockPos_ketbra (x : ι → H₁) : BlockPos (fun i j => ketbra (x i) (x j)) := by
  intro v
  simp only [ketbra_apply, inner_smul_right]
  have e : ∑ i, ∑ j, ⟪x j, v j⟫_ℂ * ⟪v i, x i⟫_ℂ =
      (starRingEnd ℂ) (∑ i, ⟪x i, v i⟫_ℂ) * ∑ j, ⟪x j, v j⟫_ℂ := by
    rw [map_sum, Finset.sum_mul_sum]
    congr 1; funext i; congr 1; funext j
    rw [inner_conj_symm, mul_comm]
  rw [e, Complex.conj_mul', ← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

end Expansion

section CPChoi

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
/-- Complete positivity holds for every finite ancilla index type, not only `Fin k`. -/
theorem isCP_iff (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCP Φ ↔ ∀ (k : Type u) [Fintype k] (X : k → k → (H₁ →ₗ[ℂ] H₁)),
      BlockPos X → BlockPos (fun a b => Φ (X a b)) := by
  constructor
  · intro h k _ X hX
    let e := Fintype.equivFin k
    have h1 := h _ (fun a b => X (e.symm a) (e.symm b)) (hX.reindex e.symm)
    have h2 := h1.reindex e
    simpa using h2
  · intro h k X hX
    have h1 := h (ULift (Fin k)) (fun a b => X a.down b.down) (hX.reindex Equiv.ulift)
    have h2 := h1.reindex Equiv.ulift.symm
    simpa using h2

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
/-- A completely positive map has a positive Choi operator, in every orthonormal basis. -/
theorem choi_blockPos_of_isCP {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) (h : IsCP Φ) : BlockPos (choi b Φ) := by
  let e := Fintype.equivFin ι
  have h1 := h _ (fun a c => ketbra (b (e.symm a)) (b (e.symm c)))
    (blockPos_ketbra (fun a => b (e.symm a)))
  have h2 := h1.reindex e
  simpa [choi] using h2

end CPChoi

/-! ## Block operators as operators on `PiLp 2 (ι → H)`; Choi positive implies Kraus form -/

section ChoiKraus

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block operator `[C i j]` as a linear map on `PiLp 2 (fun _ : ι => H₂)`. -/
noncomputable def blockOp (C : ι → ι → (H₂ →ₗ[ℂ] H₂)) :
    PiLp 2 (fun _ : ι => H₂) →ₗ[ℂ] PiLp 2 (fun _ : ι => H₂) where
  toFun w := WithLp.toLp 2 (fun i => ∑ j, C i j (w.ofLp j))
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [Finset.smul_sum]

omit [FiniteDimensional ℂ H₂] [DecidableEq ι] in
theorem blockOp_apply (C : ι → ι → (H₂ →ₗ[ℂ] H₂)) (w : PiLp 2 (fun _ : ι => H₂)) (i : ι) :
    (blockOp C w).ofLp i = ∑ j, C i j (w.ofLp j) := rfl

omit [FiniteDimensional ℂ H₂] [DecidableEq ι] in
theorem inner_blockOp (C : ι → ι → (H₂ →ₗ[ℂ] H₂)) (w : PiLp 2 (fun _ : ι => H₂)) :
    ⟪w, blockOp C w⟫_ℂ = ∑ i, ∑ j, ⟪w.ofLp i, C i j (w.ofLp j)⟫_ℂ := by
  rw [PiLp.inner_apply]
  congr 1; funext i
  rw [blockOp_apply, inner_sum]

omit [FiniteDimensional ℂ H₂] [DecidableEq ι] in
/-- Block positivity is positivity of the block operator on `PiLp 2 (ι → H₂)`. -/
theorem blockPos_iff_isPositive (C : ι → ι → (H₂ →ₗ[ℂ] H₂)) :
    BlockPos C ↔ (blockOp C).IsPositive := by
  rw [← nonneg_inner_iff_isPositive]
  constructor
  · intro h w
    rw [inner_blockOp]
    exact h w.ofLp
  · intro h v
    have := h (WithLp.toLp 2 v)
    rw [inner_blockOp] at this
    simpa using this

omit [FiniteDimensional ℂ H₁] [DecidableEq ι] in
theorem finrank_blockSpace (b : OrthonormalBasis ι ℂ H₁) :
    Module.finrank ℂ (PiLp 2 (fun _ : ι => H₂)) = Module.finrank ℂ H₁ * Module.finrank ℂ H₂ := by
  rw [(WithLp.linearEquiv 2 ℂ (ι → H₂)).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_eq_card_basis b.toBasis]

/-- Choi's theorem, hard direction: if the Choi operator of `Φ` in an orthonormal basis `b` is
positive, then `Φ` is a Kraus map with `dim H₁ · dim H₂` Kraus operators `K a : H₁ → H₂`. -/
theorem kraus_of_choi (b : OrthonormalBasis ι ℂ H₁) (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂))
    (h : BlockPos (choi b Φ)) :
    ∃ K : Fin (Module.finrank ℂ H₁ * Module.finrank ℂ H₂) → (H₁ →ₗ[ℂ] H₂), Φ = krausMap K := by
  have hT := (blockPos_iff_isPositive (choi b Φ)).mp h
  have hn := finrank_blockSpace (H₂ := H₂) b
  let u := hT.isSymmetric.eigenvectorBasis hn
  let lam := hT.isSymmetric.eigenvalues hn
  have hlam : ∀ a, 0 ≤ lam a := fun a => hT.nonneg_eigenvalues hn a
  -- spectral expansion of the block operator
  have hspec : ∀ w, blockOp (choi b Φ) w = ∑ a, ((lam a : ℂ) * ⟪u a, w⟫_ℂ) • u a := by
    intro w
    conv_lhs => rw [← u.sum_repr' w]
    rw [map_sum]
    congr 1; funext a
    rw [map_smul, hT.isSymmetric.apply_eigenvectorBasis, smul_smul, mul_comm]
    rfl
  -- blocks of the Choi operator
  have hblock : ∀ i j z, choi b Φ i j z =
      ∑ a, ((lam a : ℂ) * ⟪(u a).ofLp j, z⟫_ℂ) • (u a).ofLp i := by
    intro i j z
    have h1 := congrArg (fun w => w.ofLp i) (hspec (WithLp.toLp 2 (Pi.single j z)))
    simp only [blockOp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply] at h1
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)] at h1
    simp only [Pi.single_eq_same] at h1
    rw [h1]
    congr 1; funext a
    congr 2
    rw [PiLp.inner_apply, Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    simp
  let K : Fin (Module.finrank ℂ H₁ * Module.finrank ℂ H₂) → (H₁ →ₗ[ℂ] H₂) := fun a =>
    ∑ i, ketbra ((Real.sqrt (lam a) : ℂ) • (u a).ofLp i) (b i)
  have hK : ∀ a j, K a (b j) = (Real.sqrt (lam a) : ℂ) • (u a).ofLp j := by
    intro a j
    simp only [K, LinearMap.coe_sum, Finset.sum_apply, ketbra_apply]
    rw [Finset.sum_eq_single j]
    · rw [b.inner_eq_one, one_smul]
    · intro i _ hij
      rw [b.inner_eq_zero hij, zero_smul]
    · simp
  refine ⟨K, ?_⟩
  apply agree_on_ketbra b
  intro i j
  rw [krausMap_apply]
  simp_rw [conj_ketbra, hK]
  ext z
  change choi b Φ i j z = _
  rw [hblock, LinearMap.coe_sum, Finset.sum_apply]
  congr 1; funext a
  rw [ketbra_apply, inner_smul_left, smul_smul, Complex.conj_ofReal]
  congr 1
  have hs := Real.mul_self_sqrt (hlam a)
  rw [show (lam a : ℂ) = (Real.sqrt (lam a) : ℂ) * (Real.sqrt (lam a) : ℂ) by
    rw [← Complex.ofReal_mul, hs]]
  ring

end ChoiKraus

/-! ## Choi's theorem; trace preservation -/

section ChoiTheorem

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- Choi's theorem. For every orthonormal basis `b` of `H₁` (any finite index type) and every linear
`Φ`: `Φ` is completely positive iff its Choi operator is positive iff `Φ` is a Kraus map with
`dim H₁ · dim H₂` Kraus operators iff `Φ` is a Kraus map with some finite number of operators. -/
theorem choi_theorem {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (IsCP Φ ↔ BlockPos (choi b Φ)) ∧
    (BlockPos (choi b Φ) ↔
      ∃ K : Fin (Module.finrank ℂ H₁ * Module.finrank ℂ H₂) → (H₁ →ₗ[ℂ] H₂), Φ = krausMap K) ∧
    (IsCP Φ ↔ ∃ (r : ℕ) (K : Fin r → (H₁ →ₗ[ℂ] H₂)), Φ = krausMap K) := by
  have h12 : IsCP Φ → BlockPos (choi b Φ) := choi_blockPos_of_isCP b Φ
  have h23 := kraus_of_choi b Φ
  have h31 : ∀ (r : ℕ) (K : Fin r → (H₁ →ₗ[ℂ] H₂)), Φ = krausMap K → IsCP Φ := by
    rintro r K rfl; exact krausMap_isCP K
  refine ⟨⟨h12, fun h => ?_⟩, ⟨h23, fun ⟨K, hK⟩ => h12 (h31 _ K hK)⟩,
    ⟨fun h => ?_, fun ⟨r, K, hK⟩ => h31 r K hK⟩⟩
  · obtain ⟨K, hK⟩ := h23 h; exact h31 _ K hK
  · obtain ⟨K, hK⟩ := h23 (h12 h); exact ⟨_, K, hK⟩

/-- Basis independence of the positivity of the Choi operator: for ANY two orthonormal bases
`b`, `b'` of `H₁` (index types may differ), `C_Φ` is positive in `b` iff it is positive in `b'`. -/
theorem choi_blockPos_basis_indep {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (b : OrthonormalBasis ι ℂ H₁) (b' : OrthonormalBasis ι' ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    BlockPos (choi b Φ) ↔ BlockPos (choi b' Φ) := by
  rw [← (choi_theorem b Φ).1, (choi_theorem b' Φ).1]

theorem trace_ketbra {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (x y : E) : LinearMap.trace ℂ E (ketbra x y) = ⟪y, x⟫_ℂ := by
  rw [ketbra, LinearMap.trace_smulRight]
  simp

/-- `tr (K X K†) = tr (K† K X)`. -/
theorem trace_conj (K : H₁ →ₗ[ℂ] H₂) (X : H₁ →ₗ[ℂ] H₁) :
    LinearMap.trace ℂ H₂ (K ∘ₗ X ∘ₗ adjoint K) = LinearMap.trace ℂ H₁ (adjoint K ∘ₗ K ∘ₗ X) := by
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']

/-- A Kraus map is trace preserving iff `Σ_a K_a† K_a = 1`. -/
theorem krausMap_isTP_iff {κ : Type*} [Fintype κ] (K : κ → (H₁ →ₗ[ℂ] H₂)) :
    IsTP (krausMap K) ↔ ∑ a, adjoint (K a) ∘ₗ K a = LinearMap.id := by
  have htr : ∀ X, LinearMap.trace ℂ H₂ (krausMap K X) =
      LinearMap.trace ℂ H₁ ((∑ a, adjoint (K a) ∘ₗ K a) ∘ₗ X) := by
    intro X
    have hs : (∑ a, adjoint (K a) ∘ₗ K a) ∘ₗ X = ∑ a, adjoint (K a) ∘ₗ K a ∘ₗ X := by
      ext x; simp [LinearMap.sum_apply]
    rw [krausMap_apply, map_sum, hs, map_sum]
    congr 1; funext a
    rw [trace_conj]
  constructor
  · intro h
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, adjoint (K a) ∘ₗ K a := ⟨_, rfl⟩
    rw [← hS]
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have h1 := h (ketbra x y)
    rw [htr, ← hS, comp_ketbra, trace_ketbra, trace_ketbra] at h1
    rw [LinearMap.id_apply, h1]
  · intro h X
    rw [htr, h, LinearMap.id_comp]

/-- Partial trace over the output of the Choi operator: the operator on `H₁` whose matrix in the
basis `b` is `[tr Φ (|b i⟩⟨b j|)]`, i.e. `Tr_{H₂} C_Φ = Σ_{i,j} tr (Φ (|b i⟩⟨b j|)) |b i⟩⟨b j|`. -/
noncomputable def choiTr₂ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : H₁ →ₗ[ℂ] H₁ :=
  ∑ i, ∑ j, LinearMap.trace ℂ H₂ (Φ (ketbra (b i) (b j))) • ketbra (b i) (b j)

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
theorem inner_choiTr₂ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) (k l : ι) :
    ⟪b k, choiTr₂ b Φ (b l)⟫_ℂ = LinearMap.trace ℂ H₂ (Φ (ketbra (b k) (b l))) := by
  classical
  simp only [choiTr₂, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, ketbra_apply,
    inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  simp

omit [FiniteDimensional ℂ H₂] in
/-- Trace preservation in terms of the Choi operator: `Φ` is trace preserving iff
`Tr_{H₂} C_Φ = 1_{H₁}` (in any orthonormal basis `b`). -/
theorem isTP_iff_choiTr₂ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : IsTP Φ ↔ choiTr₂ b Φ = LinearMap.id := by
  classical
  constructor
  · intro h
    apply b.toBasis.ext
    intro l
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.id_apply]
    apply b.toBasis.ext_elem_iff.mpr ?_
    intro k
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rw [inner_choiTr₂, h, trace_ketbra]
    rw [orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hkl : k = l
    · simp [hkl]
    · simp [hkl, Ne.symm hkl]
  · intro h
    have key := agree_on_ketbra (M := ℂ) b (F := (LinearMap.trace ℂ H₂).comp Φ)
      (G := LinearMap.trace ℂ H₁) (by
        intro i j
        rw [LinearMap.comp_apply, ← inner_choiTr₂, h, LinearMap.id_apply, trace_ketbra,
          orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp b.orthonormal]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, Ne.symm hij])
    intro X
    exact LinearMap.congr_fun key X

/-- CPTP maps are exactly the Kraus maps with `Σ_a K_a† K_a = 1` (with `dim H₁ · dim H₂` Kraus
operators). -/
theorem cptp_iff_kraus (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (IsCP Φ ∧ IsTP Φ) ↔
      ∃ K : Fin (Module.finrank ℂ H₁ * Module.finrank ℂ H₂) → (H₁ →ₗ[ℂ] H₂),
        Φ = krausMap K ∧ ∑ a, adjoint (K a) ∘ₗ K a = LinearMap.id := by
  constructor
  · rintro ⟨hcp, htp⟩
    let b := stdOrthonormalBasis ℂ H₁
    obtain ⟨K, hK⟩ := (choi_theorem b Φ).2.1.mp ((choi_theorem b Φ).1.mp hcp)
    refine ⟨K, hK, ?_⟩
    rw [← krausMap_isTP_iff, ← hK]; exact htp
  · rintro ⟨K, rfl, hK⟩
    exact ⟨krausMap_isCP K, (krausMap_isTP_iff K).mpr hK⟩

end ChoiTheorem

/-! ## Environment form (Stinespring): `Φ X = Tr_E (V X V†)` with `V : H₁ → H₂ ⊗ E` -/

section Stinespring

variable {H₁ H₂ E : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- `x ↦ x ⊗ e`, from `H₂` into `H₂ ⊗ E` (Mathlib's tensor product of inner product spaces). -/
noncomputable def ins (e : E) : H₂ →ₗ[ℂ] H₂ ⊗[ℂ] E := (TensorProduct.mk ℂ H₂ E).flip e

/-- `x ⊗ e' ↦ ⟪e, e'⟫ x`, from `H₂ ⊗ E` to `H₂`. -/
noncomputable def contr (e : E) : H₂ ⊗[ℂ] E →ₗ[ℂ] H₂ :=
  (TensorProduct.rid ℂ H₂).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (innerₛₗ ℂ e)

omit [FiniteDimensional ℂ H₂] [FiniteDimensional ℂ E] in
@[simp] theorem ins_apply (e : E) (x : H₂) : ins e x = x ⊗ₜ[ℂ] e := rfl

omit [FiniteDimensional ℂ H₂] [FiniteDimensional ℂ E] in
@[simp] theorem contr_tmul (e e' : E) (x : H₂) : contr e (x ⊗ₜ[ℂ] e') = ⟪e, e'⟫_ℂ • x := by
  simp [contr]

/-- `contr e` is the adjoint of `ins e`. -/
theorem adjoint_ins (e : E) : adjoint (ins (H₂ := H₂) e) = contr e := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro w x
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y e' =>
    rw [contr_tmul, ins_apply, TensorProduct.inner_tmul, inner_smul_left, inner_conj_symm,
      mul_comm]
  | add w w' hw hw' => rw [map_add, inner_add_left, inner_add_left, hw, hw']

theorem adjoint_contr (e : E) : adjoint (contr (H₂ := H₂) e) = ins e := by
  rw [← adjoint_ins, LinearMap.adjoint_adjoint]

omit [FiniteDimensional ℂ H₂] [FiniteDimensional ℂ E] in
theorem contr_comp_ins (e e' : E) : contr (H₂ := H₂) e ∘ₗ ins e' = ⟪e, e'⟫_ℂ • LinearMap.id := by
  ext x; simp

omit [FiniteDimensional ℂ H₂] [FiniteDimensional ℂ E] in
/-- Completeness: `Σ_j ins (f j) ∘ contr (f j) = 1` on `H₂ ⊗ E` for an orthonormal basis `f` of `E`.
-/
theorem sum_ins_contr {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℂ E) :
    ∑ j, ins (H₂ := H₂) (f j) ∘ₗ contr (f j) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, contr_tmul, ins_apply,
    LinearMap.id_apply, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
  rw [f.sum_repr' y]

/-- `x' ⊗ e ↦ ⟪x, x'⟫ e`, from `H₂ ⊗ E` to `E`. -/
noncomputable def slice (x : H₂) : H₂ ⊗[ℂ] E →ₗ[ℂ] E :=
  (TensorProduct.lid ℂ E).toLinearMap ∘ₗ TensorProduct.map (innerₛₗ ℂ x) LinearMap.id

omit [FiniteDimensional ℂ H₂] [FiniteDimensional ℂ E] in
theorem inner_contr (x : H₂) (e : E) (w : H₂ ⊗[ℂ] E) :
    ⟪x, contr e w⟫_ℂ = ⟪e, slice x w⟫_ℂ := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y e' => simp [slice, mul_comm]
  | add w w' hw hw' => rw [map_add, map_add, inner_add_right, inner_add_right, hw, hw']

/-- Partial trace over the environment: `Tr_E Y = Σ_j contr (f j) ∘ Y ∘ ins (f j)` for the standard
orthonormal basis `f` of `E`; `ptrace_eq` shows that every orthonormal basis gives the same map. -/
noncomputable def ptrace (Y : (H₂ ⊗[ℂ] E) →ₗ[ℂ] (H₂ ⊗[ℂ] E)) : H₂ →ₗ[ℂ] H₂ :=
  ∑ j, contr (stdOrthonormalBasis ℂ E j) ∘ₗ Y ∘ₗ ins (stdOrthonormalBasis ℂ E j)

omit [FiniteDimensional ℂ H₂] [FiniteDimensional ℂ E] in
theorem inner_sum_contr {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℂ E)
    (Y : (H₂ ⊗[ℂ] E) →ₗ[ℂ] (H₂ ⊗[ℂ] E)) (x x' : H₂) :
    ⟪x, (∑ j, contr (f j) ∘ₗ Y ∘ₗ ins (f j)) x'⟫_ℂ =
      LinearMap.trace ℂ E (slice x ∘ₗ Y ∘ₗ TensorProduct.mk ℂ H₂ E x') := by
  rw [LinearMap.trace_eq_sum_inner _ f, LinearMap.sum_apply, inner_sum]
  congr 1; funext j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inner_contr]
  rfl

omit [FiniteDimensional ℂ H₂] in
/-- Basis independence of the partial trace: every orthonormal basis `f` of `E` gives `Tr_E`. -/
theorem ptrace_eq {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℂ E)
    (Y : (H₂ ⊗[ℂ] E) →ₗ[ℂ] (H₂ ⊗[ℂ] E)) :
    ptrace Y = ∑ j, contr (f j) ∘ₗ Y ∘ₗ ins (f j) := by
  apply LinearMap.ext
  intro x'
  apply ext_inner_left ℂ
  intro x
  rw [ptrace, inner_sum_contr, inner_sum_contr]

/-- The environment-form map `X ↦ Tr_E (V X V†)` as a linear map. -/
noncomputable def stineMap (V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] E) : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂) where
  toFun X := ptrace (V ∘ₗ X ∘ₗ adjoint V)
  map_add' X Y := by
    simp only [ptrace, LinearMap.comp_add, LinearMap.add_comp, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [ptrace, LinearMap.comp_smul, LinearMap.smul_comp, Finset.smul_sum,
      RingHom.id_apply]

theorem stineMap_apply (V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] E) (X : H₁ →ₗ[ℂ] H₁) :
    stineMap V X = ptrace (V ∘ₗ X ∘ₗ adjoint V) := rfl

/-- Environment form to Kraus form: with `K j = contr (f j) ∘ V` for any orthonormal basis `f` of
`E`, `Tr_E (V X V†) = Σ_j K_j X K_j†`. -/
theorem stineMap_eq_krausMap {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℂ E)
    (V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] E) : stineMap V = krausMap (fun j => contr (f j) ∘ₗ V) := by
  apply LinearMap.ext
  intro X
  rw [stineMap_apply, ptrace_eq f, krausMap_apply]
  congr 1; funext j
  rw [LinearMap.adjoint_comp, adjoint_contr]
  simp only [LinearMap.comp_assoc]

/-- `V† V = Σ_j K_j† K_j` for `K j = contr (f j) ∘ V`. -/
theorem adjoint_comp_self_eq_sum {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℂ E)
    (V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] E) :
    adjoint V ∘ₗ V = ∑ j, adjoint (contr (f j) ∘ₗ V) ∘ₗ (contr (f j) ∘ₗ V) := by
  have h := sum_ins_contr (H₂ := H₂) f
  calc adjoint V ∘ₗ V = adjoint V ∘ₗ (∑ j, ins (H₂ := H₂) (f j) ∘ₗ contr (f j)) ∘ₗ V := by
        rw [h, LinearMap.id_comp]
    _ = ∑ j, adjoint (contr (f j) ∘ₗ V) ∘ₗ (contr (f j) ∘ₗ V) := by
        rw [sum_comp_lin, comp_sum_lin]
        congr 1; funext j
        rw [LinearMap.adjoint_comp, adjoint_contr]
        simp only [LinearMap.comp_assoc]

/-- Every environment-form map is completely positive (any finite-dimensional environment `E`). -/
theorem stineMap_isCP (V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] E) : IsCP (stineMap V) := by
  rw [stineMap_eq_krausMap (stdOrthonormalBasis ℂ E)]
  exact krausMap_isCP _

/-- An environment-form map is trace preserving iff `V` is an isometry, `V† V = 1`. -/
theorem stineMap_isTP_iff (V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] E) :
    IsTP (stineMap V) ↔ adjoint V ∘ₗ V = LinearMap.id := by
  rw [stineMap_eq_krausMap (stdOrthonormalBasis ℂ E), krausMap_isTP_iff,
    adjoint_comp_self_eq_sum (stdOrthonormalBasis ℂ E)]

end Stinespring

section Dilation

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- The dilation of a Kraus family `K : κ → (H₁ → H₂)`: `V x = Σ_a K_a x ⊗ |a⟩` into
`H₂ ⊗ ℂ^κ`. -/
noncomputable def dilation {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → (H₁ →ₗ[ℂ] H₂)) :
    H₁ →ₗ[ℂ] H₂ ⊗[ℂ] EuclideanSpace ℂ κ :=
  ∑ a, ins (EuclideanSpace.basisFun κ ℂ a) ∘ₗ K a

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
theorem contr_comp_dilation {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → (H₁ →ₗ[ℂ] H₂))
    (j : κ) : contr (EuclideanSpace.basisFun κ ℂ j) ∘ₗ dilation K = K j := by
  rw [dilation, comp_sum_lin]
  simp_rw [← LinearMap.comp_assoc, contr_comp_ins, LinearMap.smul_comp, LinearMap.id_comp,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun κ ℂ).orthonormal]
  simp

/-- Kraus form to environment form: `Σ_a K_a X K_a† = Tr_E (V X V†)` with `V = dilation K` and
`E = ℂ^κ`. -/
theorem krausMap_eq_stineMap {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → (H₁ →ₗ[ℂ] H₂)) :
    krausMap K = stineMap (dilation K) := by
  rw [stineMap_eq_krausMap (EuclideanSpace.basisFun κ ℂ)]
  simp_rw [contr_comp_dilation]

/-- For `V = dilation K`: `V` is an isometry, `V† V = 1`, iff `Σ_a K_a† K_a = 1` (the proof uses
`V† V = Σ_a K_a† K_a`, `adjoint_comp_self_eq_sum`). -/
theorem dilation_isometry_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → (H₁ →ₗ[ℂ] H₂)) :
    adjoint (dilation K) ∘ₗ dilation K = LinearMap.id ↔
      ∑ a, adjoint (K a) ∘ₗ K a = LinearMap.id := by
  rw [adjoint_comp_self_eq_sum (EuclideanSpace.basisFun κ ℂ)]
  simp_rw [contr_comp_dilation]

end Dilation

/-! ## Unitary freedom of Kraus operators -/

section UnitaryFreedom

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem adjoint_sum_smul (u : κ → ℂ) (K : κ → (H₁ →ₗ[ℂ] H₂)) :
    adjoint (∑ a, u a • K a) = ∑ a, (starRingEnd ℂ) (u a) • adjoint (K a) := by
  rw [map_sum]
  congr 1; funext a
  rw [map_smulₛₗ]

/-- Unitarily mixed Kraus families give the same map: if `u` is unitary and
`L b = Σ_a u b a K a`, then `Σ_b L_b X L_b† = Σ_a K_a X K_a†`. -/
theorem krausMap_unitary_mix (K : κ → (H₁ →ₗ[ℂ] H₂)) (u : Matrix κ κ ℂ)
    (hu : u ∈ Matrix.unitaryGroup κ ℂ) : krausMap (fun b => ∑ a, u b a • K a) = krausMap K := by
  have hu' : ∀ a c, ∑ b, (starRingEnd ℂ) (u b c) * u b a = if c = a then 1 else 0 := by
    intro a c
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hu) c) a
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [Matrix.star_apply] using h
  have hmix : ∀ T : κ → κ → (H₂ →ₗ[ℂ] H₂),
      ∑ b, ∑ c, ∑ a, ((starRingEnd ℂ) (u b c) * u b a) • T a c = ∑ a, T a a := by
    intro T
    rw [Finset.sum_comm]
    have hc : ∀ c, ∑ b, ∑ a, ((starRingEnd ℂ) (u b c) * u b a) • T a c = T c c := by
      intro c
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hu']
      simp [ite_smul]
    simp_rw [hc]
  apply LinearMap.ext
  intro X
  rw [krausMap_apply, krausMap_apply]
  simp_rw [adjoint_sum_smul, comp_sum_lin, sum_comp_lin, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_smul]
  exact hmix (fun a c => K a ∘ₗ X ∘ₗ adjoint (K c))

/-- The vector of a map `K : H₁ → H₂` in the block space: `(K (b i))_i`. -/
noncomputable def vecOf {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁) (K : H₁ →ₗ[ℂ] H₂) :
    PiLp 2 (fun _ : ι => H₂) := WithLp.toLp 2 (fun i => K (b i))

/-- `w ↦ (⟪vec K_a, w⟫)_a`. -/
noncomputable def coefMap {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
    (K : κ → (H₁ →ₗ[ℂ] H₂)) : PiLp 2 (fun _ : ι => H₂) →ₗ[ℂ] EuclideanSpace ℂ κ where
  toFun w := WithLp.toLp 2 (fun a => ⟪vecOf b (K a), w⟫_ℂ)
  map_add' x y := by
    apply WithLp.ofLp_injective 2; funext a; simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2; funext a; simp

omit [DecidableEq κ] in
theorem inner_coefMap {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
    (K : κ → (H₁ →ₗ[ℂ] H₂)) (w w' : PiLp 2 (fun _ : ι => H₂)) :
    ⟪coefMap b K w, coefMap b K w'⟫_ℂ = ⟪w, blockOp (choi b (krausMap K)) w'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [coefMap, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, inner_conj_symm]
  simp only [blockOp_apply, choi, krausMap_apply, conj_ketbra, LinearMap.coe_sum,
    Finset.sum_apply, ketbra_apply, inner_sum, inner_smul_right, vecOf, PiLp.inner_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

/-- Unitary freedom, converse direction: if two Kraus families with the same finite index type give
the same map, they are related by a unitary matrix, `L b = Σ_a u b a K a`. -/
theorem unitary_of_krausMap_eq (K L : κ → (H₁ →ₗ[ℂ] H₂)) (h : krausMap K = krausMap L) :
    ∃ u ∈ Matrix.unitaryGroup κ ℂ, ∀ c, L c = ∑ a, u c a • K a := by
  obtain ⟨b, -⟩ : ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ H₁)) ℂ H₁,
      b = stdOrthonormalBasis ℂ H₁ := ⟨_, rfl⟩
  obtain ⟨TK, hTK⟩ : ∃ T, T = coefMap b K := ⟨_, rfl⟩
  obtain ⟨TL, hTL⟩ : ∃ T, T = coefMap b L := ⟨_, rfl⟩
  have hinner : ∀ w w', ⟪TK w, TK w'⟫_ℂ = ⟪TL w, TL w'⟫_ℂ := by
    intro w w'
    rw [hTK, hTL, inner_coefMap, inner_coefMap, h]
  have hnorm : ∀ w, ‖TL w‖ = ‖TK w‖ := by
    intro w
    have h1 := hinner w w
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖TK w‖ ^ 2 = ‖TL w‖ ^ 2 := by exact_mod_cast h1
    nlinarith [norm_nonneg (TK w), norm_nonneg (TL w), sq_nonneg (‖TK w‖ - ‖TL w‖),
      sq_nonneg (‖TK w‖ + ‖TL w‖)]
  have hker : LinearMap.ker TK ≤ LinearMap.ker TL := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [← norm_eq_zero, hnorm, hw, norm_zero]
  obtain ⟨L0, hL0def⟩ : ∃ L0 : LinearMap.range TK →ₗ[ℂ] EuclideanSpace ℂ κ,
      L0 = ((LinearMap.ker TK).liftQ TL hker).comp TK.quotKerEquivRange.symm.toLinearMap :=
    ⟨_, rfl⟩
  have hL0 : ∀ w, L0 ⟨TK w, LinearMap.mem_range_self TK w⟩ = TL w := by
    intro w
    rw [hL0def]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hL0n : ∀ y : LinearMap.range TK, ‖L0 y‖ = ‖y‖ := by
    rintro ⟨y, w, rfl⟩
    rw [Submodule.coe_norm]
    change ‖L0 ⟨TK w, LinearMap.mem_range_self TK w⟩‖ = ‖TK w‖
    rw [hL0, hnorm]
  let L0i : LinearMap.range TK →ₗᵢ[ℂ] EuclideanSpace ℂ κ := { L0 with norm_map' := hL0n }
  obtain ⟨U, hUdef⟩ : ∃ U : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ, U = L0i.extend :=
    ⟨_, rfl⟩
  have hU : ∀ w, U (TK w) = TL w := by
    intro w
    have := L0i.extend_apply ⟨TK w, LinearMap.mem_range_self TK w⟩
    rw [hUdef]
    refine this.trans ?_
    exact hL0 w
  obtain ⟨e, he⟩ : ∃ e : OrthonormalBasis κ ℂ (EuclideanSpace ℂ κ),
      e = EuclideanSpace.basisFun κ ℂ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix κ κ ℂ, M = fun c a => (U (e a)).ofLp c := ⟨_, rfl⟩
  have hUapply : ∀ (y : EuclideanSpace ℂ κ) c, (U y).ofLp c = ∑ a, M c a * y.ofLp a := by
    intro y c
    conv_lhs => rw [← e.sum_repr' y]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1; funext a
    rw [LinearIsometry.map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm, hM]
    congr 1
    simp [he, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  obtain ⟨u, hu⟩ : ∃ u : Matrix κ κ ℂ, u = Matrix.of (fun c a => (starRingEnd ℂ) (M c a)) :=
    ⟨_, rfl⟩
  refine ⟨u, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext c a
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinU := U.inner_map_map (e c) (e a)
    rw [PiLp.inner_apply, orthonormal_iff_ite.mp e.orthonormal c a] at hinU
    have hconj := congrArg (starRingEnd ℂ) hinU
    rw [map_sum] at hconj
    have key : ∀ d, (starRingEnd ℂ) ⟪(U (e c)).ofLp d, (U (e a)).ofLp d⟫_ℂ =
        M d c * (starRingEnd ℂ) (M d a) := by
      intro d
      rw [hM]
      simp only [RCLike.inner_apply, map_mul, RCLike.conj_conj]
      ring
    simp only [key] at hconj
    have key2 : ∀ d, star u c d * u d a = M d c * (starRingEnd ℂ) (M d a) := by
      intro d
      rw [Matrix.star_apply, hu, Matrix.of_apply, Matrix.of_apply, RCLike.star_def,
        RCLike.conj_conj]
    rw [Finset.sum_congr rfl (fun d _ => key2 d), hconj]
    split_ifs <;> simp
  · intro c
    apply b.toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply]
    rw [hu]
    simp only [Matrix.of_apply]
    have hvec : vecOf b (L c) = ∑ a, (starRingEnd ℂ) (M c a) • vecOf b (K a) := by
      apply ext_inner_right ℂ
      intro w
      have h1 := congrArg (fun y => y.ofLp c) (hU w)
      simp only [hTK, hTL, coefMap, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [hUapply] at h1
      rw [← h1, sum_inner]
      congr 1; funext a
      rw [inner_smul_left, RCLike.conj_conj]
    have := congrArg (fun y => y.ofLp i) hvec
    simpa [vecOf, WithLp.ofLp_sum, Finset.sum_apply] using this

/-- Unitary freedom of Kraus operators (same finite index type; pad shorter families with zero
operators, `krausMap_pad`): `Σ_a K_a X K_a† = Σ_b L_b X L_b†` for all `X` iff there is a unitary
matrix `u` with `L b = Σ_a u b a K a` for every `b`. -/
theorem unitary_freedom (K L : κ → (H₁ →ₗ[ℂ] H₂)) :
    krausMap K = krausMap L ↔ ∃ u ∈ Matrix.unitaryGroup κ ℂ, ∀ c, L c = ∑ a, u c a • K a := by
  constructor
  · exact unitary_of_krausMap_eq K L
  · rintro ⟨u, hu, hL⟩
    have : L = fun c => ∑ a, u c a • K a := funext hL
    rw [this, krausMap_unitary_mix K u hu]

/-- Padding a Kraus family with zero operators does not change the map. -/
theorem krausMap_pad {r s : ℕ} (K : Fin r → (H₁ →ₗ[ℂ] H₂)) :
    krausMap (fun i : Fin (r + s) => if h : (i : ℕ) < r then K ⟨i, h⟩ else 0) = krausMap K := by
  apply LinearMap.ext
  intro X
  rw [krausMap_apply, krausMap_apply, Fin.sum_univ_add]
  simp

end UnitaryFreedom

/-! ## Physical processes from a joint unitary step with unjoined surroundings -/

section PairStep

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The adjoint of a unitary (a linear isometry equivalence) is its inverse. -/
theorem adjoint_unitary (U : (H ⊗[ℂ] E) ≃ₗᵢ[ℂ] (H ⊗[ℂ] E)) :
    adjoint (U.toLinearEquiv.toLinearMap) = U.symm.toLinearEquiv.toLinearMap := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ E] in
/-- `ins φ ∘ X ∘ contr φ = X ⊗ |φ⟩⟨φ|`. -/
theorem ins_comp_contr (X : H →ₗ[ℂ] H) (φ : E) :
    ins φ ∘ₗ X ∘ₗ contr φ = TensorProduct.map X (ketbra φ φ) := by
  apply TensorProduct.ext'
  intro x e
  simp [TensorProduct.tmul_smul]

/-- One joint step: the surroundings start in `|φ⟩⟨φ|` (a state when `‖φ‖ = 1`; the definition takes
any `φ : E`), unjoined from the system (the product `X ⊗ |φ⟩⟨φ|`); a joint unitary `U` of system and
surroundings acts; the surroundings are discarded: `X ↦ Tr_E (U (X ⊗ |φ⟩⟨φ|) U†)` (here
`U† = U⁻¹`, `adjoint_unitary`). -/
noncomputable def pairStep (U : (H ⊗[ℂ] E) ≃ₗᵢ[ℂ] (H ⊗[ℂ] E)) (φ : E) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun X := ptrace (U.toLinearEquiv.toLinearMap ∘ₗ TensorProduct.map X (ketbra φ φ) ∘ₗ
    U.symm.toLinearEquiv.toLinearMap)
  map_add' X Y := by
    simp only [TensorProduct.map_add_left, LinearMap.comp_add, LinearMap.add_comp, ptrace,
      Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [TensorProduct.map_smul_left, LinearMap.comp_smul, LinearMap.smul_comp, ptrace,
      Finset.smul_sum, RingHom.id_apply]

omit [FiniteDimensional ℂ H] in
theorem pairStep_apply (U : (H ⊗[ℂ] E) ≃ₗᵢ[ℂ] (H ⊗[ℂ] E)) (φ : E) (X : H →ₗ[ℂ] H) :
    pairStep U φ X = ptrace (U.toLinearEquiv.toLinearMap ∘ₗ TensorProduct.map X (ketbra φ φ) ∘ₗ
      U.symm.toLinearEquiv.toLinearMap) := rfl

/-- The joint step is the environment form with `V = U ∘ ins φ`. -/
theorem pairStep_eq_stineMap (U : (H ⊗[ℂ] E) ≃ₗᵢ[ℂ] (H ⊗[ℂ] E)) (φ : E) :
    pairStep U φ = stineMap (U.toLinearEquiv.toLinearMap ∘ₗ ins φ) := by
  apply LinearMap.ext
  intro X
  rw [pairStep_apply, stineMap_apply, LinearMap.adjoint_comp, adjoint_ins, adjoint_unitary,
    ← ins_comp_contr]
  simp only [LinearMap.comp_assoc]

/-- Every joint step from unjoined surroundings in a unit state (`‖φ‖ = 1`) is completely positive
and trace preserving. -/
theorem pairStep_cptp (U : (H ⊗[ℂ] E) ≃ₗᵢ[ℂ] (H ⊗[ℂ] E)) (φ : E) (hφ : ‖φ‖ = 1) :
    IsCP (pairStep U φ) ∧ IsTP (pairStep U φ) := by
  rw [pairStep_eq_stineMap]
  refine ⟨stineMap_isCP _, (stineMap_isTP_iff _).mpr ?_⟩
  rw [LinearMap.adjoint_comp, adjoint_ins, adjoint_unitary]
  have h1 : U.symm.toLinearEquiv.toLinearMap ∘ₗ U.toLinearEquiv.toLinearMap = LinearMap.id := by
    ext w; simp
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (ins φ), h1, LinearMap.id_comp,
    contr_comp_ins, inner_self_eq_norm_sq_to_K, hφ]
  simp

end PairStep

section PairStepConverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Every CPTP map on `H` is a joint unitary step with unjoined surroundings: there are `r`, a
unitary `U` of `H ⊗ ℂ^(r+1)` and a unit vector `φ` with `Φ X = Tr_E (U (X ⊗ |φ⟩⟨φ|) U†)` for all
`X`. Together with `pairStep_cptp`: the CPTP maps are exactly these processes. -/
theorem pairStep_of_cptp (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (hcp : IsCP Φ) (htp : IsTP Φ) :
    ∃ (r : ℕ) (U : (H ⊗[ℂ] EuclideanSpace ℂ (Fin (r + 1))) ≃ₗᵢ[ℂ]
      (H ⊗[ℂ] EuclideanSpace ℂ (Fin (r + 1)))) (φ : EuclideanSpace ℂ (Fin (r + 1))),
      ‖φ‖ = 1 ∧ Φ = pairStep U φ := by
  obtain ⟨K, hΦ, hK⟩ := (cptp_iff_kraus Φ).mp ⟨hcp, htp⟩
  let K' : Fin (Module.finrank ℂ H * Module.finrank ℂ H + 1) → (H →ₗ[ℂ] H) := Fin.snoc K 0
  have hK'map : krausMap K' = krausMap K := by
    apply LinearMap.ext; intro X
    rw [krausMap_apply, krausMap_apply, Fin.sum_univ_castSucc]
    simp [K']
  have hK'sum : ∑ a, adjoint (K' a) ∘ₗ K' a = LinearMap.id := by
    rw [Fin.sum_univ_castSucc]
    simp [K', hK]
  obtain ⟨V, hV⟩ : ∃ V, V = dilation K' := ⟨_, rfl⟩
  have hVV : adjoint V ∘ₗ V = LinearMap.id := by
    rw [hV]; exact (dilation_isometry_iff K').mpr hK'sum
  have hΦV : Φ = stineMap V := by rw [hΦ, ← hK'map, hV, krausMap_eq_stineMap]
  let e := EuclideanSpace.basisFun (Fin (Module.finrank ℂ H * Module.finrank ℂ H + 1)) ℂ
  let φ := e 0
  have hφ : ‖φ‖ = 1 := e.orthonormal.1 0
  have hins : ∀ x y : H, ⟪ins (H₂ := H) φ x, ins φ y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    rw [ins_apply, ins_apply, TensorProduct.inner_tmul, inner_self_eq_norm_sq_to_K, hφ]
    simp
  have hVi : ∀ x y : H, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hVV, LinearMap.id_apply]
  let I1 := (ins (H₂ := H) φ).isometryOfInner hins
  let I2 := V.isometryOfInner hVi
  let R := LinearIsometry.equivRange I1
  let L0 : LinearMap.range I1.toLinearMap →ₗᵢ[ℂ]
      (H ⊗[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ H * Module.finrank ℂ H + 1))) :=
    I2.comp R.symm.toLinearIsometry
  let U := L0.extend.toLinearIsometryEquiv rfl
  have hU : ∀ x, U (x ⊗ₜ[ℂ] φ) = V x := by
    intro x
    have h1 := L0.extend_apply ⟨I1 x, LinearMap.mem_range_self I1.toLinearMap x⟩
    have h2 : R x = ⟨I1 x, LinearMap.mem_range_self I1.toLinearMap x⟩ := rfl
    change L0.extend (I1 x) = V x
    rw [h1]
    change I2 (R.symm ⟨I1 x, LinearMap.mem_range_self I1.toLinearMap x⟩) = V x
    rw [← h2, LinearIsometryEquiv.symm_apply_apply]
    rfl
  refine ⟨Module.finrank ℂ H * Module.finrank ℂ H, U, φ, hφ, ?_⟩
  rw [hΦV, pairStep_eq_stineMap]
  congr 1
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, ins_apply]
  exact (hU x).symm

end PairStepConverse

/-! ## Positivity is weaker than complete positivity: the transpose map -/

section Transpose

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transpose in an orthonormal basis `b`: `X ↦ Σ_{i,j} ⟪b i, X (b j)⟫ |b j⟩⟨b i|`. -/
noncomputable def transposeMap (b : OrthonormalBasis ι ℂ H) : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun X := ∑ i, ∑ j, ⟪b i, X (b j)⟫_ℂ • ketbra (b j) (b i)
  map_add' X Y := by
    simp only [LinearMap.add_apply, inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [LinearMap.smul_apply, inner_smul_right, smul_smul, Finset.smul_sum,
      RingHom.id_apply]

omit [FiniteDimensional ℂ H] in
theorem transposeMap_ketbra (b : OrthonormalBasis ι ℂ H) (k l : ι) :
    transposeMap b (ketbra (b k) (b l)) = ketbra (b l) (b k) := by
  have hb := orthonormal_iff_ite.mp b.orthonormal
  change ∑ i, ∑ j, ⟪b i, ketbra (b k) (b l) (b j)⟫_ℂ • ketbra (b j) (b i) = _
  simp only [ketbra_apply, inner_smul_right, hb]
  simp [ite_smul, Finset.sum_ite_eq, Finset.sum_ite_eq']

omit [FiniteDimensional ℂ H] [DecidableEq ι] in
/-- The transpose map is positive: it sends every positive operator (`0 ≤ ⟪x, X x⟫` for all `x`) to
a positive operator. -/
theorem transposeMap_positive (b : OrthonormalBasis ι ℂ H) (X : H →ₗ[ℂ] H)
    (hX : ∀ x, 0 ≤ ⟪x, X x⟫_ℂ) : ∀ x, 0 ≤ ⟪x, transposeMap b X x⟫_ℂ := by
  intro x
  have e : ⟪x, transposeMap b X x⟫_ℂ =
      ⟪∑ k, ⟪x, b k⟫_ℂ • b k, X (∑ k, ⟪x, b k⟫_ℂ • b k)⟫_ℂ := by
    change ⟪x, (∑ i, ∑ j, ⟪b i, X (b j)⟫_ℂ • ketbra (b j) (b i)) x⟫_ℂ = _
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, ketbra_apply,
      inner_sum, inner_smul_right, map_sum, map_smul, sum_inner, inner_smul_left, inner_conj_symm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e]
  exact hX _

omit [FiniteDimensional ℂ H] in
/-- The transpose map is NOT completely positive as soon as the basis has two distinct indices
(dimension at least two): already `id_2 ⊗ transpose` fails on a positive block operator. -/
theorem transposeMap_not_cp (b : OrthonormalBasis ι ℂ H) {i₀ i₁ : ι} (h : i₀ ≠ i₁) :
    ¬ IsCP (transposeMap b) := by
  intro hcp
  have hb := orthonormal_iff_ite.mp b.orthonormal
  let f : Fin 2 → ι := ![i₀, i₁]
  have h1 := hcp 2 (fun a c => ketbra (b (f a)) (b (f c))) (blockPos_ketbra (fun a => b (f a)))
  simp only [transposeMap_ketbra] at h1
  have h2 := h1 ![b i₁, -b i₀]
  simp only [Fin.sum_univ_two, ketbra_apply, inner_smul_right, f, Matrix.cons_val_zero,
    Matrix.cons_val_one, inner_neg_left, inner_neg_right, hb, if_neg h, if_neg (Ne.symm h)] at h2
  norm_num at h2

/-- Example in dimension two: on `ℂ²` with its standard orthonormal basis, the transpose map is
positive and not completely positive. -/
theorem transpose_positive_not_cp_C2 :
    (∀ X : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2), (∀ x, 0 ≤ ⟪x, X x⟫_ℂ) →
      ∀ x, 0 ≤ ⟪x, transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ) X x⟫_ℂ) ∧
    ¬ IsCP (transposeMap (EuclideanSpace.basisFun (Fin 2) ℂ)) :=
  ⟨fun X hX => transposeMap_positive _ X hX, transposeMap_not_cp _ (i₀ := 0) (i₁ := 1) (by decide)⟩

end Transpose

/-! ## Physical processes: maps that send every extended state to a state -/

section Physical

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- A block density operator: a positive block operator with total trace `Σ_a tr (X a a) = 1` (a
state of the system together with a `k`-level ancilla). -/
def IsBlockDensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k : Type*} [Fintype k]
    (X : k → k → (E →ₗ[ℂ] E)) : Prop :=
  BlockPos X ∧ ∑ a, LinearMap.trace ℂ E (X a a) = 1

/-- `Φ` is a physical process: for EVERY `k : ℕ`, `id_k ⊗ Φ` maps states of system plus ancilla to
states. -/
def IsPhysical (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : Prop :=
  ∀ (k : ℕ) (X : Fin k → Fin k → (H₁ →ₗ[ℂ] H₁)), IsBlockDensity X →
    IsBlockDensity (fun a b => Φ (X a b))

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
theorem physical_of_cptp (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) (hcp : IsCP Φ) (htp : IsTP Φ) :
    IsPhysical Φ := by
  intro k X ⟨hX, htr⟩
  refine ⟨hcp k X hX, ?_⟩
  rw [Finset.sum_congr rfl (fun a _ => htp (X a a))]
  exact htr

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
theorem ketbra_add_left (x x' : H₂) (y : H₁) : ketbra (x + x') y = ketbra x y + ketbra x' y := by
  ext z; simp [smul_add]

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
theorem ketbra_add_right (x : H₂) (y y' : H₁) : ketbra x (y + y') = ketbra x y + ketbra x y' := by
  ext z; simp [add_smul]

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
theorem ketbra_smul_left (c : ℂ) (x : H₂) (y : H₁) : ketbra (c • x) y = c • ketbra x y := by
  ext z; simp [smul_smul, mul_comm]

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
theorem ketbra_smul_right (c : ℂ) (x : H₂) (y : H₁) :
    ketbra x (c • y) = (starRingEnd ℂ) c • ketbra x y := by
  ext z; simp [smul_smul, mul_comm]

omit [FiniteDimensional ℂ H₁] in
/-- A linear functional on operators that vanishes on every `|z⟩⟨z|` vanishes on every rank-one map
`|x⟩⟨y|` (polarization; no finite dimension is assumed). -/
theorem functional_zero_of_ketbra_self (f : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] ℂ)
    (h : ∀ z, f (ketbra z z) = 0) : ∀ x y : H₁, f (ketbra x y) = 0 := by
  intro x y
  have hexp : ∀ c : ℂ, f (ketbra (x + c • y) (x + c • y)) =
      f (ketbra x x) + (starRingEnd ℂ) c * f (ketbra x y) + c * f (ketbra y x) +
        (c * (starRingEnd ℂ) c) * f (ketbra y y) := by
    intro c
    rw [ketbra_add_left, ketbra_add_right, ketbra_add_right, ketbra_smul_left, ketbra_smul_left,
      ketbra_smul_right, ketbra_smul_right, smul_smul]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have h1 := hexp 1
  have hI := hexp Complex.I
  rw [h, h x, h y] at h1 hI
  simp only [map_one, one_mul, Complex.conj_I] at h1 hI
  have : 2 * f (ketbra x y) = 0 := by
    linear_combination (-1 : ℂ) * h1 + (-Complex.I) * hI +
      (f (ketbra x y) - f (ketbra y x)) * Complex.I_sq
  simpa using this

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
theorem trace_ketbra_self_nonneg_diag {k : Type*} [Fintype k] [DecidableEq k]
    {X : k → k → (H₁ →ₗ[ℂ] H₁)} (hX : BlockPos X) (a : k) (x : H₁) : 0 ≤ ⟪x, X a a x⟫_ℂ := by
  have := hX (Pi.single a x)
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)] at this
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)] at this
  simpa using this

omit [FiniteDimensional ℂ H₂] in
theorem blockPos_trace_nonneg {k : Type*} [Fintype k] [DecidableEq k]
    {X : k → k → (H₁ →ₗ[ℂ] H₁)} (hX : BlockPos X) : 0 ≤ ∑ a, LinearMap.trace ℂ H₁ (X a a) := by
  apply Finset.sum_nonneg
  intro a _
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H₁)]
  exact Finset.sum_nonneg (fun i _ => trace_ketbra_self_nonneg_diag hX a _)

omit [FiniteDimensional ℂ H₂] in
/-- Physical processes are exactly the CPTP maps. -/
theorem physical_iff_cptp (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsPhysical Φ ↔ IsCP Φ ∧ IsTP Φ := by
  constructor
  · intro hph
    constructor
    · -- complete positivity
      intro k X hX v
      obtain ⟨t, ht⟩ : ∃ t, t = ∑ a, LinearMap.trace ℂ H₁ (X a a) := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := ht ▸ blockPos_trace_nonneg hX
      have hsc : ∀ (c : ℝ), 0 ≤ c → BlockPos (fun a b => (c : ℂ) • X a b) := by
        intro c hc w
        simp only [LinearMap.smul_apply, inner_smul_right, ← Finset.mul_sum]
        exact mul_nonneg (Complex.zero_le_real.mpr hc) (hX w)
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, ∑ b, ⟪v a, Φ (X a b) (v b)⟫_ℂ := ⟨_, rfl⟩
      rw [← hS]
      rcases eq_or_lt_of_le ht0 with h0 | hpos
      · -- zero total trace: perturb by a fixed state when one exists
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; rw [hS]; simp
        rcases subsingleton_or_nontrivial H₁ with hsub | hnt
        · have : ∀ a b, X a b = 0 := fun a b => Subsingleton.elim _ _
          rw [hS]; simp [this]
        obtain ⟨u, hu⟩ : ∃ u : H₁, ‖u‖ = 1 := by
          obtain ⟨x, hx⟩ := exists_ne (0 : H₁)
          exact ⟨(‖x‖⁻¹ : ℂ) • x, by rw [norm_smul]; simp [hx]⟩
        let a₀ : Fin k := ⟨0, hk⟩
        let D : Fin k → Fin k → (H₁ →ₗ[ℂ] H₁) := fun a b =>
          if a = a₀ ∧ b = a₀ then ketbra u u else 0
        have hD : BlockPos D := by
          intro w
          have := blockPos_ketbra (fun _ : Unit => u) (fun _ => w a₀)
          simp only [Finset.univ_unique, Finset.sum_singleton] at this
          simp only [D]
          rw [Finset.sum_eq_single a₀ (fun c _ hc => by simp [hc]) (by simp)]
          rw [Finset.sum_eq_single a₀ (fun c _ hc => by simp [hc]) (by simp)]
          simpa using this
        have hDtr : ∑ a, LinearMap.trace ℂ H₁ (D a a) = 1 := by
          simp only [D]
          rw [Finset.sum_eq_single a₀ (fun c _ hc => by simp [hc]) (by simp)]
          simp [trace_ketbra, inner_self_eq_norm_sq_to_K, hu]
        obtain ⟨SD, hSD⟩ : ∃ SD, SD = ∑ a, ∑ b, ⟪v a, Φ (D a b) (v b)⟫_ℂ := ⟨_, rfl⟩
        have key : ∀ c : ℝ, 0 ≤ c → 0 ≤ SD + (c : ℂ) * S := by
          intro c hc
          have hY : IsBlockDensity (fun a b => D a b + (c : ℂ) • X a b) := by
            refine ⟨fun w => ?_, ?_⟩
            · have h1 := hD w
              have h2 := hsc c hc w
              simp only [LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]
              exact add_nonneg h1 h2
            · simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hDtr,
                ← ht, ← h0, smul_zero, add_zero]
          have := (hph k _ hY).1 v
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
            inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum] at this
          rw [hSD, hS]; exact this
        rw [Complex.nonneg_iff]
        have k1 := Complex.nonneg_iff.mp (key 1 zero_le_one)
        have k2 := Complex.nonneg_iff.mp (key 2 zero_le_two)
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, one_mul] at k1 k2
        refine ⟨?_, by linarith [k1.2, k2.2]⟩
        by_contra hneg
        push_neg at hneg
        have k3 := Complex.nonneg_iff.mp (key (2 * (|SD.re| + 1) / (-S.re)) (by
          apply div_nonneg (by positivity); linarith))
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero] at k3
        have hSre : 0 < -S.re := by linarith
        have hne : S.re ≠ 0 := by linarith
        have : 2 * (|SD.re| + 1) / (-S.re) * S.re = -(2 * (|SD.re| + 1)) := by
          field_simp
        rw [this] at k3
        linarith [k3.1, le_abs_self SD.re, abs_nonneg SD.re]
      · -- positive total trace: rescale to a state
        have hre : 0 < t.re := by
          have := Complex.lt_def.mp hpos
          simpa using this.1
        have hY : IsBlockDensity (fun a b => (((t.re)⁻¹ : ℝ) : ℂ) • X a b) := by
          refine ⟨hsc _ (inv_nonneg.mpr hre.le), ?_⟩
          simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, ← ht]
          have him : t.im = 0 := (Complex.nonneg_iff.mp ht0).2.symm
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, him, hre.ne']
        have := (hph k _ hY).1 v
        simp only [map_smul, LinearMap.smul_apply, inner_smul_right, ← Finset.mul_sum,
          ← hS] at this
        have hmul := mul_nonneg (Complex.zero_le_real.mpr hre.le) this
        rwa [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hre.ne', Complex.ofReal_one,
          one_mul] at hmul
    · -- trace preservation
      have hself : ∀ z : H₁, LinearMap.trace ℂ H₂ (Φ (ketbra z z)) =
          LinearMap.trace ℂ H₁ (ketbra z z) := by
        intro z
        rcases eq_or_ne z 0 with hz | hz
        · subst hz; simp [ketbra]
        obtain ⟨u, hu1, hzu⟩ : ∃ u : H₁, ‖u‖ = 1 ∧ z = (‖z‖ : ℂ) • u :=
          ⟨(‖z‖⁻¹ : ℂ) • z, by rw [norm_smul]; simp [hz], by
            rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)]; simp⟩
        have hst : IsBlockDensity (fun _ _ : Fin 1 => ketbra u u) := by
          refine ⟨blockPos_ketbra (fun _ : Fin 1 => u), ?_⟩
          simp [trace_ketbra, inner_self_eq_norm_sq_to_K, hu1]
        have h1 := (hph 1 _ hst).2
        simp only [Finset.univ_unique, Finset.sum_singleton] at h1
        rw [hzu, ketbra_smul_left, ketbra_smul_right, smul_smul, map_smul, map_smul, map_smul, h1,
          trace_ketbra, inner_self_eq_norm_sq_to_K, hu1]
        simp
      let f : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] ℂ := (LinearMap.trace ℂ H₂).comp Φ - LinearMap.trace ℂ H₁
      have hf := functional_zero_of_ketbra_self f (fun z => by simp [f, hself z])
      have hext := agree_on_ketbra (M := ℂ) (stdOrthonormalBasis ℂ H₁) (F := f) (G := 0)
        (fun i j => by simpa using hf _ _)
      intro X
      have := LinearMap.congr_fun hext X
      simpa [f, sub_eq_zero] using this
  · rintro ⟨hcp, htp⟩; exact physical_of_cptp Φ hcp htp

end Physical

/-! ## The flagship -/

section Flagship

/-- CP iff environment form: `Φ` is completely positive iff `Φ X = Tr_E (V X V†)` for a linear
`V : H₁ → H₂ ⊗ ℂ^(d₁ d₂)` (`d₁ = dim H₁`, `d₂ = dim H₂`). -/
theorem isCP_iff_stinespring {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [FiniteDimensional ℂ H₂] (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCP Φ ↔ ∃ V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] EuclideanSpace ℂ
      (Fin (Module.finrank ℂ H₁ * Module.finrank ℂ H₂)), Φ = stineMap V := by
  constructor
  · intro h
    let b := stdOrthonormalBasis ℂ H₁
    obtain ⟨K, hK⟩ := (choi_theorem b Φ).2.1.mp ((choi_theorem b Φ).1.mp h)
    exact ⟨dilation K, by rw [hK, krausMap_eq_stineMap]⟩
  · rintro ⟨V, rfl⟩
    exact stineMap_isCP V

/-- Q-0164 flagship: quantum channels on arbitrary finite-dimensional complex inner product spaces
`H₁`, `H₂` (`d₁ = dim H₁`, `d₂ = dim H₂`; maps `Φ : End H₁ → End H₂` are `ℂ`-linear).
(1) For every orthonormal basis `b` of `H₁`: `Φ` completely positive (`id_k ⊗ Φ` positive for all
`k`) iff the Choi operator in `b` is positive iff `Φ` has a Kraus form with `d₁ d₂` operators iff
`Φ = Tr_E (V · V†)` for a linear `V : H₁ → H₂ ⊗ ℂ^(d₁ d₂)`.
(2) Positivity of the Choi operator does not depend on the orthonormal basis.
(3) For every finite-dimensional environment `E` and linear `V : H₁ → H₂ ⊗ E`, `Tr_E (V · V†)` is
completely positive, and trace preserving iff `V† V = 1`.
(4) For every finite Kraus family `K`: trace preserving iff `Σ K_a† K_a = 1` iff `V† V = 1` for
`V = dilation K`, and `Σ_a K_a X K_a† = Tr_E (V X V†)` with `E = ℂ^κ`; and for every `Φ` and every
orthonormal basis `b` of `H₁`, trace preserving iff `Tr_{H₂} C_Φ = 1` (`C_Φ` taken in `b`).
(5) CPTP iff Kraus form with `Σ K_a† K_a = 1` (`d₁ d₂` operators).
(6) Unitary freedom: two Kraus families on the same finite index type give the same map iff they
are related by a unitary matrix.
(7) Physical processes (for every `k`, `id_k ⊗ Φ` maps states of the system plus a `k`-level
ancilla to states) are exactly the CPTP maps.
(8) The transpose map in any orthonormal basis of `H₁` with two distinct indices is positive and
not completely positive.
(9) For every finite-dimensional `E`, every unitary `U` of `H₁ ⊗ E` and every unit vector `φ : E`,
the joint step `pairStep U φ` (surroundings unjoined, in the state `|φ⟩⟨φ|`) is CPTP, and every CPTP
map on `End H₁` is such a step with `E = ℂ^(r+1)` for some `r`. -/
theorem Q0164_quantum_channels_kraus_stinespring_complete {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂] :
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H₁)
        (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)),
      (IsCP Φ ↔ BlockPos (choi b Φ)) ∧
      (IsCP Φ ↔ ∃ K : Fin (Module.finrank ℂ H₁ * Module.finrank ℂ H₂) → (H₁ →ₗ[ℂ] H₂),
        Φ = krausMap K) ∧
      (IsCP Φ ↔ ∃ V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] EuclideanSpace ℂ
        (Fin (Module.finrank ℂ H₁ * Module.finrank ℂ H₂)), Φ = stineMap V)) ∧
    (∀ {ι ι' : Type u} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
        (b : OrthonormalBasis ι ℂ H₁) (b' : OrthonormalBasis ι' ℂ H₁)
        (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)),
      BlockPos (choi b Φ) ↔ BlockPos (choi b' Φ)) ∧
    (∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (V : H₁ →ₗ[ℂ] H₂ ⊗[ℂ] E),
      IsCP (stineMap V) ∧ (IsTP (stineMap V) ↔ adjoint V ∘ₗ V = LinearMap.id)) ∧
    (∀ {κ : Type u} [Fintype κ] [DecidableEq κ] (K : κ → (H₁ →ₗ[ℂ] H₂)),
      (IsTP (krausMap K) ↔ ∑ a, adjoint (K a) ∘ₗ K a = LinearMap.id) ∧
      (adjoint (dilation K) ∘ₗ dilation K = LinearMap.id ↔
        ∑ a, adjoint (K a) ∘ₗ K a = LinearMap.id) ∧
      krausMap K = stineMap (dilation K)) ∧
    (∀ {ι : Type u} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
        (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)), IsTP Φ ↔ choiTr₂ b Φ = LinearMap.id) ∧
    (∀ Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂), (IsCP Φ ∧ IsTP Φ) ↔
      ∃ K : Fin (Module.finrank ℂ H₁ * Module.finrank ℂ H₂) → (H₁ →ₗ[ℂ] H₂),
        Φ = krausMap K ∧ ∑ a, adjoint (K a) ∘ₗ K a = LinearMap.id) ∧
    (∀ {κ : Type u} [Fintype κ] [DecidableEq κ] (K L : κ → (H₁ →ₗ[ℂ] H₂)),
      krausMap K = krausMap L ↔ ∃ u ∈ Matrix.unitaryGroup κ ℂ, ∀ c, L c = ∑ a, u c a • K a) ∧
    (∀ Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂), IsPhysical Φ ↔ IsCP Φ ∧ IsTP Φ) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H₁) (i₀ i₁ : ι),
      i₀ ≠ i₁ → (∀ X : H₁ →ₗ[ℂ] H₁, (∀ x, 0 ≤ ⟪x, X x⟫_ℂ) →
        ∀ x, 0 ≤ ⟪x, transposeMap b X x⟫_ℂ) ∧ ¬ IsCP (transposeMap b)) ∧
    (∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (U : (H₁ ⊗[ℂ] E) ≃ₗᵢ[ℂ] (H₁ ⊗[ℂ] E)) (φ : E), ‖φ‖ = 1 →
      IsCP (pairStep U φ) ∧ IsTP (pairStep U φ)) ∧
    (∀ Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁), IsCP Φ → IsTP Φ →
      ∃ (r : ℕ) (U : (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin (r + 1))) ≃ₗᵢ[ℂ]
        (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin (r + 1)))) (φ : EuclideanSpace ℂ (Fin (r + 1))),
        ‖φ‖ = 1 ∧ Φ = pairStep U φ) := by
  refine ⟨fun b Φ => ⟨(choi_theorem b Φ).1, ?_, isCP_iff_stinespring Φ⟩,
    fun b b' Φ => choi_blockPos_basis_indep b b' Φ,
    fun V => ⟨stineMap_isCP V, stineMap_isTP_iff V⟩,
    fun K => ⟨krausMap_isTP_iff K, dilation_isometry_iff K, krausMap_eq_stineMap K⟩,
    fun b Φ => isTP_iff_choiTr₂ b Φ, cptp_iff_kraus, unitary_freedom, physical_iff_cptp,
    fun b i₀ i₁ h => ⟨transposeMap_positive b, transposeMap_not_cp b h⟩,
    fun U φ hφ => pairStep_cptp U φ hφ, pairStep_of_cptp⟩
  exact ((choi_theorem b Φ).1).trans (choi_theorem b Φ).2.1

end Flagship

end W23Q0164

namespace W23Q0231

open scoped InnerProductSpace ComplexOrder
open LinearMap (adjoint)
open W23Q0164

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-! ## Setting: code space, noise, recovery -/

/-- `P` is an orthogonal projection: `P† = P` and `P P = P`. Its range is the code space; every
subspace `C` gives one (`isOrthProj_starProjection`). -/
def IsOrthProj (P : H →ₗ[ℂ] H) : Prop := adjoint P = P ∧ P ∘ₗ P = P

/-- The Knill-Laflamme condition for the code with projection `P` and the noise operators
`E : ι → (H → H)`: there is a matrix `α` with `P E_a† E_b P = α a b P` for all `a`, `b`. -/
def KLCondition {ι : Type*} (P : H →ₗ[ℂ] H) (E : ι → (H →ₗ[ℂ] H)) : Prop :=
  ∃ α : Matrix ι ι ℂ, ∀ a b, P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P = α a b • P

/-- Correctability: there is a completely positive trace-preserving recovery `R` and a constant `c`
with `R (Σ_a E_a ρ E_a†) = c ρ` for EVERY operator `ρ` supported on the code (`P ρ P = ρ`). -/
def Correctable {ι : Type*} [Fintype ι] (P : H →ₗ[ℂ] H) (E : ι → (H →ₗ[ℂ] H)) : Prop :=
  ∃ R : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H), IsCP R ∧ IsTP R ∧
    ∃ c : ℂ, ∀ ρ : H →ₗ[ℂ] H, P ∘ₗ ρ ∘ₗ P = ρ → R (krausMap E ρ) = c • ρ

/-- The orthogonal projection onto a subspace `C` is an orthogonal projection with range `C`. -/
theorem isOrthProj_starProjection (C : Submodule ℂ H) :
    IsOrthProj (C.starProjection : H →ₗ[ℂ] H) ∧
      LinearMap.range (C.starProjection : H →ₗ[ℂ] H) = C := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    exact C.starProjection_isSymmetric x y
  · ext v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [Submodule.starProjection_eq_self_iff]
    rw [Submodule.starProjection_apply]
    exact Submodule.coe_mem _
  · exact C.range_starProjection

/-! ## Two lemmas -/

omit [FiniteDimensional ℂ H] in
/-- If `Σ_j |w j⟩⟨w j| = c |ψ⟩⟨ψ|`, every `w j` is a multiple of `ψ`. -/
theorem rankOne_sum_multiple {κ : Type*} [Fintype κ] (w : κ → H) (ψ : H) (c : ℂ)
    (h : ∑ j, ketbra (w j) (w j) = c • ketbra ψ ψ) : ∀ j, ∃ l : ℂ, w j = l • ψ := by
  intro j
  have hzero : ∀ φ, ⟪ψ, φ⟫_ℂ = 0 → ⟪w j, φ⟫_ℂ = 0 := by
    intro φ hφ
    have h1 := congrArg (fun T => ⟪φ, T φ⟫_ℂ) h
    simp only [LinearMap.coe_sum, Finset.sum_apply, ketbra_apply, inner_sum, inner_smul_right,
      LinearMap.smul_apply, hφ, zero_mul, mul_zero] at h1
    have h2 : ∑ i, ‖⟪w i, φ⟫_ℂ‖ ^ 2 = 0 := by
      have : ∑ i, (((‖⟪w i, φ⟫_ℂ‖ ^ 2 : ℝ)) : ℂ) = 0 := by
        rw [← h1]
        congr 1; funext i
        rw [← inner_conj_symm φ (w i), Complex.mul_conj']
        norm_cast
      exact_mod_cast this
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖⟪w i, φ⟫_ℂ‖)).mp h2 j
      (Finset.mem_univ j)
    simpa using h3
  have hmem : w j ∈ (ℂ ∙ ψ)ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro φ hφ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hφ
    rw [← inner_conj_symm, hzero φ hφ, map_zero]
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hmem
  obtain ⟨l, hl⟩ := hmem
  exact ⟨l, hl.symm⟩

/-- If every vector of the range of an idempotent `P` is an eigenvector of `M`, then `M P = l P` for
one scalar `l`. -/
theorem scalar_on_range (M P : H →ₗ[ℂ] H) (hPP : P ∘ₗ P = P)
    (h : ∀ ψ, P ψ = ψ → ∃ l : ℂ, M ψ = l • ψ) : ∃ l : ℂ, M ∘ₗ P = l • P := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hP (LinearMap.ext hcon)
  have hfix : ∀ w, P (P w) = P w := fun w => LinearMap.congr_fun hPP w
  obtain ⟨l₀, hl₀⟩ := h (P v) (hfix v)
  refine ⟨l₀, LinearMap.ext (fun w => ?_)⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  obtain ⟨l, hl⟩ := h (P w) (hfix w)
  obtain ⟨μ, hμ⟩ := h (P v + P w) (by rw [map_add, hfix, hfix])
  rw [map_add, hl₀, hl] at hμ
  simp only [smul_add] at hμ
  have hrel : (l₀ - μ) • P v + (l - μ) • P w = 0 := by
    calc (l₀ - μ) • P v + (l - μ) • P w = (l₀ • P v + l • P w) - (μ • P v + μ • P w) := by
          rw [sub_smul, sub_smul]; abel
      _ = 0 := by rw [hμ, sub_self]
  by_cases hlμ : l = μ
  · rw [hlμ, sub_self, zero_smul, add_zero, smul_eq_zero] at hrel
    rcases hrel with h1 | h1
    · rw [hl, hlμ, sub_eq_zero.mp h1]
    · exact absurd h1 hv
  · have hw : P w = ((μ - l₀) / (l - μ)) • P v := by
      have hne : l - μ ≠ 0 := sub_ne_zero.mpr hlμ
      have : (l - μ) • P w = (μ - l₀) • P v := by
        rw [show μ - l₀ = -(l₀ - μ) by ring, neg_smul, eq_neg_iff_add_eq_zero, add_comm]
        exact hrel
      rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← this, smul_smul, inv_mul_cancel₀ hne,
        one_smul]
    rw [hw, map_smul, hl₀, smul_comm]

/-! ## Necessity: correctability forces the Knill-Laflamme condition -/

theorem orthProj_comp_ketbra (P : H →ₗ[ℂ] H) (hP : IsOrthProj P) (ψ : H) (hψ : P ψ = ψ) :
    P ∘ₗ ketbra ψ ψ ∘ₗ P = ketbra ψ ψ := by
  rw [ketbra_comp, comp_ketbra, hP.1, hψ]

/-- Necessity (Knill-Laflamme). Let `P` be an orthogonal projection (code space = range of `P`),
`E : ι → (H → H)` any finite family of noise operators, and suppose there is a completely positive
trace-preserving recovery `R` (no Kraus form is assumed) and a constant `c` with
`R (Σ_a E_a ρ E_a†) = c ρ` for every `ρ` with `P ρ P = ρ`. Then there is a positive semidefinite
matrix `α` with `P E_a† E_b P = α a b P` for all `a`, `b`. -/
theorem kl_necessity {ι : Type*} [Fintype ι] (P : H →ₗ[ℂ] H) (hP : IsOrthProj P)
    (E : ι → (H →ₗ[ℂ] H)) (hcorr : Correctable P E) :
    ∃ α : Matrix ι ι ℂ, α.PosSemidef ∧ ∀ a b, P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P = α a b • P := by
  obtain ⟨R, hcp, htp, c, hc⟩ := hcorr
  obtain ⟨K, hRK, hKsum⟩ := (cptp_iff_kraus R).mp ⟨hcp, htp⟩
  -- each `K r ∘ E a` acts as a scalar on the code
  have hscal : ∀ r a, ∃ l : ℂ, (K r ∘ₗ E a) ∘ₗ P = l • P := by
    intro r a
    apply scalar_on_range _ P hP.2
    intro ψ hψ
    have h1 := hc (ketbra ψ ψ) (orthProj_comp_ketbra P hP ψ hψ)
    have h2 : ∑ p : _ × ι, ketbra (K p.1 (E p.2 ψ)) (K p.1 (E p.2 ψ)) = c • ketbra ψ ψ := by
      rw [← h1, hRK, Fintype.sum_prod_type, krausMap_apply]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [krausMap_apply, sum_comp_lin, comp_sum_lin]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [conj_ketbra, conj_ketbra]
    obtain ⟨l, hl⟩ := rankOne_sum_multiple _ ψ c h2 (r, a)
    exact ⟨l, hl⟩
  choose lam hlam using hscal
  refine ⟨Matrix.conjTranspose (Matrix.of lam) * Matrix.of lam,
    Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  intro a b
  have hins : P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P =
      P ∘ₗ adjoint (E a) ∘ₗ (∑ r, adjoint (K r) ∘ₗ K r) ∘ₗ E b ∘ₗ P := by
    rw [hKsum, LinearMap.id_comp]
  rw [hins, sum_comp_lin, comp_sum_lin, comp_sum_lin]
  have hterm : ∀ r, P ∘ₗ adjoint (E a) ∘ₗ (adjoint (K r) ∘ₗ K r) ∘ₗ E b ∘ₗ P =
      ((starRingEnd ℂ) (lam r a) * lam r b) • P := by
    intro r
    have ha := hlam r a
    have hb := hlam r b
    have hadj : P ∘ₗ adjoint (E a) ∘ₗ adjoint (K r) = (starRingEnd ℂ) (lam r a) • P := by
      have := congrArg adjoint ha
      rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hP.1, map_smulₛₗ, hP.1] at this
      rw [← LinearMap.comp_assoc]
      exact this
    calc P ∘ₗ adjoint (E a) ∘ₗ (adjoint (K r) ∘ₗ K r) ∘ₗ E b ∘ₗ P
        = (P ∘ₗ adjoint (E a) ∘ₗ adjoint (K r)) ∘ₗ ((K r ∘ₗ E b) ∘ₗ P) := by
          simp only [LinearMap.comp_assoc]
      _ = ((starRingEnd ℂ) (lam r a) * lam r b) • P := by
          rw [hadj, hb, LinearMap.smul_comp, LinearMap.comp_smul, hP.2, smul_smul]
  simp_rw [hterm]
  rw [← Finset.sum_smul]
  congr 1

/-! ## Sufficiency: an explicit recovery channel -/

/-- For an orthogonal projection `P` with `P E_a† E_b P = α a b P` for all `a`, `b`, `α` is the Gram
matrix `α a b = ⟪E a ψ, E b ψ⟫` of the vectors `E a ψ`, for any unit vector `ψ` with `P ψ = ψ`. -/
theorem kl_alpha_eq_gram {ι : Type*} (P : H →ₗ[ℂ] H) (hP : IsOrthProj P) (E : ι → (H →ₗ[ℂ] H))
    (α : Matrix ι ι ℂ) (hKL : ∀ a b, P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P = α a b • P) (ψ : H)
    (hψ : P ψ = ψ) (hn : ‖ψ‖ = 1) : α = Matrix.gram ℂ (fun a => E a ψ) := by
  ext a b
  have h1 := congrArg (fun T => ⟪ψ, T ψ⟫_ℂ) (hKL a b)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, inner_smul_right, hψ] at h1
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
  rw [hψψ, mul_one] at h1
  rw [Matrix.gram_apply, ← LinearMap.adjoint_inner_right, ← h1, ← LinearMap.adjoint_inner_left P,
    hP.1, hψ]

/-- For a nonzero code projection, the Knill-Laflamme matrix `α` is positive semidefinite. -/
theorem kl_alpha_posSemidef {ι : Type*} [Fintype ι] (P : H →ₗ[ℂ] H) (hP : IsOrthProj P)
    (hP0 : P ≠ 0) (E : ι → (H →ₗ[ℂ] H)) (α : Matrix ι ι ℂ)
    (hKL : ∀ a b, P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P = α a b • P) : α.PosSemidef := by
  obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hP0 (LinearMap.ext hcon)
  have hfix : P (P v) = P v := LinearMap.congr_fun hP.2 v
  let ψ := ((‖P v‖⁻¹ : ℝ) : ℂ) • P v
  have hψ : P ψ = ψ := by simp only [ψ, map_smul, hfix]
  have hn : ‖ψ‖ = 1 := by
    simp only [ψ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  rw [kl_alpha_eq_gram P hP E α hKL ψ hψ hn]
  exact Matrix.posSemidef_gram ℂ _

/-- Sufficiency (Knill-Laflamme), with an explicit recovery. Let `P` be a nonzero orthogonal
projection, `E : ι → (H → H)` any finite family of noise operators and `α` any matrix with
`P E_a† E_b P = α a b P` for all `a`, `b`. Then there is a completely positive trace-preserving
recovery `R` with `R (Σ_a E_a ρ E_a†) = (tr α) ρ` for EVERY `ρ` with `P ρ P = ρ`. Construction:
diagonalize `α = U D U†`, rotate the errors `F_k = Σ_a U a k E_a`, take recovery operators
`(1/√d_k) P F_k†` for `d_k > 0` and the complement `1 - Q`,
`Q = Σ_{k : d_k > 0} (1/d_k) F_k P F_k†`. -/
theorem kl_sufficiency {ι : Type*} [Fintype ι] [DecidableEq ι] (P : H →ₗ[ℂ] H)
    (hP : IsOrthProj P) (hP0 : P ≠ 0) (E : ι → (H →ₗ[ℂ] H)) (α : Matrix ι ι ℂ)
    (hKL : ∀ a b, P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P = α a b • P) :
    ∃ R : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H), IsCP R ∧ IsTP R ∧
      ∀ ρ : H →ₗ[ℂ] H, P ∘ₗ ρ ∘ₗ P = ρ → R (krausMap E ρ) = α.trace • ρ := by
  have hpsd := kl_alpha_posSemidef P hP hP0 E α hKL
  have hα := hpsd.isHermitian
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix ι ι ℂ, U = (hα.eigenvectorUnitary : Matrix ι ι ℂ) := ⟨_, rfl⟩
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := by rw [hUdef]; exact hα.eigenvectorUnitary.2
  obtain ⟨d, hddef⟩ : ∃ d : ι → ℝ, d = hα.eigenvalues := ⟨_, rfl⟩
  have hd : ∀ k, 0 ≤ d k := by intro k; rw [hddef]; exact hpsd.eigenvalues_nonneg k
  have hdiag : star U * α * U = Matrix.diagonal (fun k => (d k : ℂ)) := by
    have := hα.conjStarAlgAut_star_eigenvectorUnitary
    rw [hUdef, hddef]
    simpa [Unitary.conjStarAlgAut_apply, mul_assoc] using this
  let F : ι → (H →ₗ[ℂ] H) := fun k => ∑ a, U a k • E a
  -- the rotated errors are orthogonal on the code
  have hF : ∀ k l, P ∘ₗ adjoint (F k) ∘ₗ F l ∘ₗ P = (if k = l then (d k : ℂ) else 0) • P := by
    intro k l
    have e1 : P ∘ₗ adjoint (F k) ∘ₗ F l ∘ₗ P =
        ∑ b, ∑ a, (U b l * (starRingEnd ℂ) (U a k)) • (P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P) := by
      simp only [F, adjoint_sum_smul, sum_comp_lin, comp_sum_lin, LinearMap.smul_comp,
        LinearMap.comp_smul, Finset.smul_sum, smul_smul]
    rw [e1]
    simp_rw [hKL, smul_smul, ← Finset.sum_smul]
    congr 1
    have h2 := congrFun (congrFun hdiag k) l
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at h2
    simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Finset.sum_mul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
    ring
  -- Kraus freedom: the rotated errors give the same noise channel
  have hFE : krausMap F = krausMap E := by
    have hUt : U.transpose ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      have : star U.transpose * U.transpose = (U * star U).transpose := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
      rw [this, h1, Matrix.transpose_one]
    have := krausMap_unitary_mix E U.transpose hUt
    simpa [F, Matrix.transpose_apply] using this
  obtain ⟨sc, hscdef⟩ : ∃ sc : ι → ℝ, sc = fun k => if 0 < d k then (Real.sqrt (d k))⁻¹ else 0 :=
    ⟨_, rfl⟩
  have hs1 : ∀ k, sc k ^ 2 * d k ^ 2 = d k := by
    intro k
    rw [hscdef]
    by_cases hk : 0 < d k
    · simp only [hk, if_true, inv_pow, Real.sq_sqrt hk.le]
      field_simp
    · have : d k = 0 := le_antisymm (not_lt.mp hk) (hd k)
      simp [this]
  have hs2 : ∀ k, 0 < d k → sc k ^ 2 * d k = 1 := by
    intro k hk
    rw [hscdef]
    simp only [hk, if_true, inv_pow, Real.sq_sqrt hk.le]
    field_simp
  have hs3 : ∀ k, ¬ 0 < d k → sc k = 0 := by
    intro k hk; rw [hscdef]; simp [hk]
  have hFP0 : ∀ k, ¬ 0 < d k → F k ∘ₗ P = 0 := by
    intro k hk
    have hd0 : d k = 0 := le_antisymm (not_lt.mp hk) (hd k)
    have hzero : P ∘ₗ adjoint (F k) ∘ₗ F k ∘ₗ P = 0 := by
      rw [hF k k, if_pos rfl, hd0]; simp
    apply LinearMap.ext
    intro v
    have hPP : P (P v) = P v := LinearMap.congr_fun hP.2 v
    have h1 : ⟪F k (P v), F k (P v)⟫_ℂ = 0 := by
      have hsa := LinearMap.adjoint_inner_left P (adjoint (F k) (F k (P v))) (P v)
      rw [hP.1, hPP] at hsa
      calc ⟪F k (P v), F k (P v)⟫_ℂ = ⟪P v, adjoint (F k) (F k (P v))⟫_ℂ :=
            (LinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪P v, (P ∘ₗ adjoint (F k) ∘ₗ F k ∘ₗ P) v⟫_ℂ := hsa
        _ = 0 := by rw [hzero]; simp
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    exact inner_self_eq_zero.mp h1
  -- recovery operators
  let Rk : ι → (H →ₗ[ℂ] H) := fun k => ((sc k : ℝ) : ℂ) • (P ∘ₗ adjoint (F k))
  obtain ⟨Q, hQdef⟩ : ∃ Q : H →ₗ[ℂ] H, Q = ∑ k, (((sc k) ^ 2 : ℝ) : ℂ) • (F k ∘ₗ P ∘ₗ adjoint (F k)) :=
    ⟨_, rfl⟩
  have hRR : ∀ k, adjoint (Rk k) ∘ₗ Rk k = (((sc k) ^ 2 : ℝ) : ℂ) • (F k ∘ₗ P ∘ₗ adjoint (F k)) := by
    intro k
    simp only [Rk, map_smulₛₗ, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, hP.1,
      Complex.conj_ofReal, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    congr 1
    · push_cast; ring
    · simp only [LinearMap.comp_assoc]
      rw [← LinearMap.comp_assoc (adjoint (F k)) P P, hP.2]
  have hQF : ∀ l, Q ∘ₗ F l ∘ₗ P = F l ∘ₗ P := by
    intro l
    have e1 : Q ∘ₗ F l ∘ₗ P = ∑ k, (((sc k) ^ 2 : ℝ) : ℂ) • (F k ∘ₗ (P ∘ₗ adjoint (F k) ∘ₗ F l ∘ₗ P)) := by
      simp only [hQdef, sum_comp_lin, LinearMap.smul_comp, LinearMap.comp_assoc]
    rw [e1]
    simp_rw [hF, LinearMap.comp_smul, smul_smul]
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
    simp only [if_true]
    by_cases hl : 0 < d l
    · rw [← Complex.ofReal_mul, hs2 l hl, Complex.ofReal_one, one_smul]
    · rw [hFP0 l hl, smul_zero]
  have hQadj : adjoint Q = Q := by
    simp only [hQdef, map_sum, map_smulₛₗ, Complex.conj_ofReal, LinearMap.adjoint_comp,
      LinearMap.adjoint_adjoint, hP.1, LinearMap.comp_assoc]
  have hQQ : Q ∘ₗ Q = Q := by
    calc Q ∘ₗ Q = Q ∘ₗ (∑ k, (((sc k) ^ 2 : ℝ) : ℂ) • (F k ∘ₗ P ∘ₗ adjoint (F k))) := by
          rw [← hQdef]
      _ = ∑ k, (((sc k) ^ 2 : ℝ) : ℂ) • ((Q ∘ₗ F k ∘ₗ P) ∘ₗ adjoint (F k)) := by
          rw [comp_sum_lin]
          simp only [LinearMap.comp_smul, LinearMap.comp_assoc]
      _ = ∑ k, (((sc k) ^ 2 : ℝ) : ℂ) • ((F k ∘ₗ P) ∘ₗ adjoint (F k)) := by
          simp_rw [hQF]
      _ = Q := by
          rw [hQdef]
          simp only [LinearMap.comp_assoc]
  let Rfam : Option ι → (H →ₗ[ℂ] H) := fun o => Option.elim o (LinearMap.id - Q) Rk
  refine ⟨krausMap Rfam, krausMap_isCP Rfam, ?_, ?_⟩
  · rw [krausMap_isTP_iff, Fintype.sum_option]
    have hsum : ∑ k, adjoint (Rfam (some k)) ∘ₗ Rfam (some k) = Q := by
      rw [hQdef]
      exact Finset.sum_congr rfl (fun k _ => hRR k)
    rw [hsum]
    change adjoint (LinearMap.id - Q) ∘ₗ (LinearMap.id - Q) + Q = LinearMap.id
    rw [map_sub, LinearMap.adjoint_id, hQadj, LinearMap.sub_comp, LinearMap.comp_sub,
      LinearMap.comp_sub, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp, hQQ]
    abel
  · intro ρ hρ
    rw [← hFE, krausMap_apply, krausMap_apply, Fintype.sum_option]
    have hρ' : ∀ T : H →ₗ[ℂ] H, T ∘ₗ (∑ l, F l ∘ₗ ρ ∘ₗ adjoint (F l)) ∘ₗ adjoint T =
        ∑ l, ((T ∘ₗ F l) ∘ₗ P) ∘ₗ ρ ∘ₗ adjoint ((T ∘ₗ F l) ∘ₗ P) := by
      intro T
      rw [sum_comp_lin, comp_sum_lin]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      conv_lhs => rw [← hρ]
      simp only [LinearMap.adjoint_comp, hP.1, LinearMap.comp_assoc]
    have hcP : ∀ c : ℂ, (c • P) ∘ₗ ρ ∘ₗ adjoint (c • P) = (c * (starRingEnd ℂ) c) • ρ := by
      intro c
      rw [map_smulₛₗ, hP.1, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul, hρ,
        smul_smul]
    rw [hρ', Finset.sum_congr rfl (fun k _ => hρ' (Rfam (some k)))]
    have hnone : ∀ l, ((Rfam none ∘ₗ F l) ∘ₗ P) = 0 := by
      intro l
      simp only [Rfam, Option.elim, LinearMap.sub_comp, LinearMap.id_comp]
      rw [LinearMap.comp_assoc, hQF, sub_self]
    have hsome : ∀ k l, ((Rfam (some k) ∘ₗ F l) ∘ₗ P) =
        ((sc k : ℂ) * (if k = l then (d k : ℂ) else 0)) • P := by
      intro k l
      simp only [Rfam, Option.elim, Rk, LinearMap.smul_comp, LinearMap.comp_assoc]
      rw [hF, smul_smul]
    simp_rw [hnone, hsome, hcP]
    simp only [LinearMap.zero_comp, Finset.sum_const_zero, zero_add]
    rw [hα.trace_eq_sum_eigenvalues, ← hddef, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [Ne.symm hl]) (by simp), if_pos rfl]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have h' : sc k * d k * (sc k * d k) = d k := by linear_combination hs1 k
    have h'' := congrArg (fun x : ℝ => (x : ℂ)) h'
    push_cast at h''
    exact h''

/-! ## The Knill-Laflamme theorem; the recovery constant -/

/-- The Knill-Laflamme theorem: for a nonzero orthogonal projection `P` (a nonzero code space) and
any finite family of noise operators, the code is correctable by some CPTP recovery iff the
Knill-Laflamme condition holds. -/
theorem kl_theorem {ι : Type*} [Fintype ι] [DecidableEq ι] (P : H →ₗ[ℂ] H) (hP : IsOrthProj P)
    (hP0 : P ≠ 0) (E : ι → (H →ₗ[ℂ] H)) : Correctable P E ↔ KLCondition P E := by
  constructor
  · intro h
    obtain ⟨α, -, hα⟩ := kl_necessity P hP E h
    exact ⟨α, hα⟩
  · rintro ⟨α, hα⟩
    obtain ⟨R, hcp, htp, hR⟩ := kl_sufficiency P hP hP0 E α hα
    exact ⟨R, hcp, htp, α.trace, hR⟩

/-- `tr (Σ_a E_a X E_a†) = tr ((Σ_a E_a† E_a) X)`. -/
theorem trace_krausMap {ι : Type*} [Fintype ι] (E : ι → (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (krausMap E X) =
      LinearMap.trace ℂ H ((∑ a, adjoint (E a) ∘ₗ E a) ∘ₗ X) := by
  rw [krausMap_apply, map_sum, sum_comp_lin, map_sum]
  congr 1; funext a
  rw [trace_conj, LinearMap.comp_assoc]

/-- The recovery constant is forced: if `P` is a nonzero orthogonal projection,
`P E_a† E_b P = α a b P` for all `a`, `b`, and a trace-preserving `R` (complete positivity is not
needed) gives `R (Σ_a E_a ρ E_a†) = c ρ` for every `ρ` with `P ρ P = ρ`, then `c = tr α`. -/
theorem kl_constant {ι : Type*} [Fintype ι] (P : H →ₗ[ℂ] H) (hP : IsOrthProj P) (hP0 : P ≠ 0)
    (E : ι → (H →ₗ[ℂ] H)) (α : Matrix ι ι ℂ)
    (hKL : ∀ a b, P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P = α a b • P)
    (R : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (htp : IsTP R) (c : ℂ)
    (hc : ∀ ρ : H →ₗ[ℂ] H, P ∘ₗ ρ ∘ₗ P = ρ → R (krausMap E ρ) = c • ρ) : c = α.trace := by
  obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hP0 (LinearMap.ext hcon)
  have hfix : P (P v) = P v := LinearMap.congr_fun hP.2 v
  let ψ := ((‖P v‖⁻¹ : ℝ) : ℂ) • P v
  have hψ : P ψ = ψ := by simp only [ψ, map_smul, hfix]
  have hn : ‖ψ‖ = 1 := by
    simp only [ψ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
  have h1 := congrArg (LinearMap.trace ℂ H) (hc (ketbra ψ ψ) (orthProj_comp_ketbra P hP ψ hψ))
  rw [htp, trace_krausMap, map_smul, trace_ketbra, hψψ, comp_ketbra, trace_ketbra] at h1
  rw [smul_eq_mul, mul_one] at h1
  rw [← h1, kl_alpha_eq_gram P hP E α hKL ψ hψ hn, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.gram_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, inner_sum, LinearMap.adjoint_inner_right]

/-- Trace-preserving noise on the code: for any nonzero linear `P` with `P E_a† E_b P = α a b P` for
all `a`, `b` and `P (Σ_a E_a† E_a) P = P` (for instance `Σ_a E_a† E_a = 1` when `P P = P`),
`tr α = 1`. With `kl_sufficiency` this gives exact recovery (`kl_exact_recovery`). -/
theorem kl_trace_one {ι : Type*} [Fintype ι] (P : H →ₗ[ℂ] H) (hP0 : P ≠ 0)
    (E : ι → (H →ₗ[ℂ] H)) (α : Matrix ι ι ℂ)
    (hKL : ∀ a b, P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P = α a b • P)
    (hTP : P ∘ₗ (∑ a, adjoint (E a) ∘ₗ E a) ∘ₗ P = P) : α.trace = 1 := by
  have h1 : P ∘ₗ (∑ a, adjoint (E a) ∘ₗ E a) ∘ₗ P = α.trace • P := by
    rw [sum_comp_lin, comp_sum_lin, Matrix.trace, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.diag_apply, ← hKL a a]
    simp only [LinearMap.comp_assoc]
  rw [hTP] at h1
  have h2 : (α.trace - 1) • P = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp h2 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hP0

/-- Exact recovery for trace-preserving noise: for a nonzero orthogonal projection `P`, under the
Knill-Laflamme condition `P E_a† E_b P = α a b P` and `P (Σ_a E_a† E_a) P = P`, some CPTP `R` has
`R (Σ_a E_a ρ E_a†) = ρ` for every `ρ` with `P ρ P = ρ`. -/
theorem kl_exact_recovery {ι : Type*} [Fintype ι] [DecidableEq ι] (P : H →ₗ[ℂ] H)
    (hP : IsOrthProj P) (hP0 : P ≠ 0) (E : ι → (H →ₗ[ℂ] H)) (α : Matrix ι ι ℂ)
    (hKL : ∀ a b, P ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ P = α a b • P)
    (hTP : P ∘ₗ (∑ a, adjoint (E a) ∘ₗ E a) ∘ₗ P = P) :
    ∃ R : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H), IsCP R ∧ IsTP R ∧
      ∀ ρ : H →ₗ[ℂ] H, P ∘ₗ ρ ∘ₗ P = ρ → R (krausMap E ρ) = ρ := by
  obtain ⟨R, hcp, htp, hR⟩ := kl_sufficiency P hP hP0 E α hKL
  refine ⟨R, hcp, htp, fun ρ hρ => ?_⟩
  rw [hR ρ hρ, kl_trace_one P hP0 E α hKL hTP, one_smul]

/-! ## Example: the three-qubit bit-flip code -/

section BitFlip

/-- Flip of bit `i` of a three-bit string. -/
def flipE (i : Fin 3) : Equiv.Perm (Fin 3 → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- The four error patterns: no flip, flip of bit 1, 2 or 3. -/
def bitFlip : Fin 4 → Equiv.Perm (Fin 3 → Bool) :=
  ![Equiv.refl _, flipE 0, flipE 1, flipE 2]

/-- `|000⟩` and `|111⟩` as bit strings. -/
def c0 : Fin 3 → Bool := fun _ => false
def c1 : Fin 3 → Bool := fun _ => true

/-- For all error patterns `a`, `b`: `(bitFlip a)⁻¹ (bitFlip b 000)` is never `111`,
`(bitFlip a)⁻¹ (bitFlip b 111)` is never `000`, and `(bitFlip a)⁻¹ (bitFlip b c) = c` iff `a = b`,
for `c = 000` and for `c = 111` (each pattern flips at most one bit). -/
theorem bitFlip_facts : ∀ a b : Fin 4,
    (((bitFlip a).symm ((bitFlip b) c0) = c0) ↔ a = b) ∧
    ((bitFlip a).symm ((bitFlip b) c0) ≠ c1) ∧
    (((bitFlip a).symm ((bitFlip b) c1) = c1) ↔ a = b) ∧
    ((bitFlip a).symm ((bitFlip b) c1) ≠ c0) := by
  decide

/-- The permutation operator `|y⟩ ↦ |σ y⟩` on `ℂ^(2^3) = EuclideanSpace ℂ (Fin 3 → Bool)`. -/
noncomputable def permOp (σ : Equiv.Perm (Fin 3 → Bool)) :
    EuclideanSpace ℂ (Fin 3 → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 → Bool) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ).toLinearEquiv.toLinearMap

/-- Basis vector `|y⟩`. -/
noncomputable def ket (y : Fin 3 → Bool) : EuclideanSpace ℂ (Fin 3 → Bool) :=
  EuclideanSpace.single y 1

theorem permOp_ket (σ : Equiv.Perm (Fin 3 → Bool)) (y : Fin 3 → Bool) :
    permOp σ (ket y) = ket (σ y) := by
  simp [permOp, ket, EuclideanSpace.piLpCongrLeft_single]

theorem adjoint_permOp (σ : Equiv.Perm (Fin 3 → Bool)) : adjoint (permOp σ) = permOp σ.symm := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  simp only [permOp, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [← LinearIsometryEquiv.piLpCongrLeft_symm, ← LinearIsometryEquiv.inner_map_map
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ), LinearIsometryEquiv.apply_symm_apply]

theorem inner_ket (x y : Fin 3 → Bool) : ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  simp [ket, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]

/-- The code projection `|000⟩⟨000| + |111⟩⟨111|`. -/
noncomputable def codeP : EuclideanSpace ℂ (Fin 3 → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 → Bool) :=
  ketbra (ket c0) (ket c0) + ketbra (ket c1) (ket c1)

theorem c0_ne_c1 : c0 ≠ c1 := by decide

theorem codeP_ket (z : Fin 3 → Bool) :
    codeP (ket z) = (if z = c0 then (1 : ℂ) else 0) • ket c0 + (if z = c1 then (1 : ℂ) else 0) • ket c1 := by
  simp only [codeP, LinearMap.add_apply, ketbra_apply, inner_ket]
  simp only [@eq_comm _ c0 z, @eq_comm _ c1 z]

theorem ket_basis (z : Fin 3 → Bool) : EuclideanSpace.basisFun (Fin 3 → Bool) ℂ z = ket z := by
  rw [EuclideanSpace.basisFun_apply]; rfl

/-- The code projection is an orthogonal projection, nonzero, with range `span {|000⟩, |111⟩}`. -/
theorem codeP_props : IsOrthProj codeP ∧ codeP ≠ 0 ∧
    LinearMap.range codeP = Submodule.span ℂ {ket c0, ket c1} := by
  have hne := c0_ne_c1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [codeP, adjoint_ketbra]
  · apply (EuclideanSpace.basisFun (Fin 3 → Bool) ℂ).toBasis.ext
    intro z
    simp only [OrthonormalBasis.coe_toBasis, ket_basis, LinearMap.comp_apply, codeP_ket, map_add,
      map_smul]
    simp [hne, Ne.symm hne]
  · intro h
    have := LinearMap.congr_fun h (ket c0)
    rw [codeP_ket] at this
    simp [hne] at this
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3 → Bool) => v.ofLp c0) this
    simp [ket, EuclideanSpace.single_apply] at h2
  · apply le_antisymm
    · rintro w ⟨v, rfl⟩
      simp only [codeP, LinearMap.add_apply, ketbra_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro w (rfl | rfl)
      · exact ⟨ket c0, by rw [codeP_ket]; simp [hne]⟩
      · exact ⟨ket c1, by rw [codeP_ket]; simp [Ne.symm hne]⟩

/-- Knill-Laflamme condition of the bit-flip code for the four errors `I, X₁, X₂, X₃`:
`P X_a† X_b P = δ_ab P`. -/
theorem bitFlip_KL (a b : Fin 4) :
    codeP ∘ₗ adjoint (permOp (bitFlip a)) ∘ₗ permOp (bitFlip b) ∘ₗ codeP =
      (if a = b then (1 : ℂ) else 0) • codeP := by
  have hne := c0_ne_c1
  obtain ⟨f1, f2, f3, f4⟩ := bitFlip_facts a b
  apply (EuclideanSpace.basisFun (Fin 3 → Bool) ℂ).toBasis.ext
  intro z
  simp only [OrthonormalBasis.coe_toBasis, ket_basis, LinearMap.comp_apply, LinearMap.smul_apply,
    codeP_ket, map_add, map_smul, permOp_ket, adjoint_permOp]
  simp only [smul_add, smul_smul]
  by_cases hab : a = b
  · subst hab
    simp [Equiv.symm_apply_apply, hne, Ne.symm hne]
  · have g1 : ¬ (bitFlip a).symm ((bitFlip b) c0) = c0 := fun h => hab (f1.mp h)
    have g3 : ¬ (bitFlip a).symm ((bitFlip b) c1) = c1 := fun h => hab (f3.mp h)
    simp [g1, f2, g3, f4, hab]

/-- The bit-flip code corrects `{I, X₁, X₂, X₃}`: for every weight vector `p ≥ 0` with
`Σ p = 1`, the noise `ρ ↦ Σ_a p_a X_a ρ X_a†` is CPTP and some CPTP recovery `R` restores every
operator on the code exactly. -/
theorem bitFlip_corrects (p : Fin 4 → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    IsCP (krausMap (fun a => ((Real.sqrt (p a) : ℝ) : ℂ) • permOp (bitFlip a))) ∧
    IsTP (krausMap (fun a => ((Real.sqrt (p a) : ℝ) : ℂ) • permOp (bitFlip a))) ∧
    ∃ R : (EuclideanSpace ℂ (Fin 3 → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 → Bool)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 3 → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 → Bool)),
      IsCP R ∧ IsTP R ∧ ∀ ρ, codeP ∘ₗ ρ ∘ₗ codeP = ρ →
        R (krausMap (fun a => ((Real.sqrt (p a) : ℝ) : ℂ) • permOp (bitFlip a)) ρ) = ρ := by
  have hXX : ∀ a, adjoint (permOp (bitFlip a)) ∘ₗ permOp (bitFlip a) = LinearMap.id := by
    intro a
    rw [adjoint_permOp]
    apply LinearMap.ext; intro v
    simp [permOp, ← LinearIsometryEquiv.piLpCongrLeft_symm]
  have hEE : ∑ a, adjoint (((Real.sqrt (p a) : ℝ) : ℂ) • permOp (bitFlip a)) ∘ₗ
      (((Real.sqrt (p a) : ℝ) : ℂ) • permOp (bitFlip a)) = LinearMap.id := by
    simp only [map_smulₛₗ, Complex.conj_ofReal, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      hXX]
    rw [← Finset.sum_smul]
    have : ∑ a, ((Real.sqrt (p a) : ℝ) : ℂ) * ((Real.sqrt (p a) : ℝ) : ℂ) = 1 := by
      have h' : ∑ a, Real.sqrt (p a) * Real.sqrt (p a) = 1 := by
        rw [← hsum]; exact Finset.sum_congr rfl (fun a _ => Real.mul_self_sqrt (hp a))
      exact_mod_cast h'
    rw [this, one_smul]
  refine ⟨krausMap_isCP _, (krausMap_isTP_iff _).mpr hEE, ?_⟩
  obtain ⟨hP, hP0, -⟩ := codeP_props
  apply kl_exact_recovery codeP hP hP0 _ (Matrix.diagonal (fun a => (p a : ℂ)))
  · intro a b
    simp only [map_smulₛₗ, Complex.conj_ofReal, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    rw [bitFlip_KL, smul_smul, Matrix.diagonal_apply]
    congr 1
    by_cases hab : a = b
    · subst hab
      simp only [if_true, mul_one]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp a)]
    · simp [hab]
  · rw [hEE, LinearMap.id_comp, hP.2]

end BitFlip

/-! ## The flagship -/

/-- A nonzero subspace has a nonzero orthogonal projection. -/
theorem starProjection_ne_zero (C : Submodule ℂ H) (hC : C ≠ ⊥) :
    (C.starProjection : H →ₗ[ℂ] H) ≠ 0 := by
  intro h
  apply hC
  rw [← (isOrthProj_starProjection C).2, h, LinearMap.range_zero]

universe u

/-- Q-0231 flagship: the Knill-Laflamme theorem on an arbitrary finite-dimensional complex inner
product space `H`, for an arbitrary nonzero code subspace `C` with orthogonal projection
`P = C.starProjection` and an arbitrary finite family of noise operators `E : ι → (H → H)`
(noise channel `ρ ↦ Σ_a E_a ρ E_a†`, not assumed trace preserving).
(1) `C` is correctable (some CPTP `R` and constant `c` with `R (Σ_a E_a ρ E_a†) = c ρ` for every
`ρ` with `P ρ P = ρ`) iff there is `α` with `P E_a† E_b P = α a b P` for all `a`, `b`.
(2) Correctability gives such an `α` that is positive semidefinite (any CPTP recovery; no Kraus
form assumed).
(3) Conversely every such `α` is positive semidefinite and some CPTP recovery (constructed in the
proof of `kl_sufficiency`) has `R (Σ_a E_a ρ E_a†) = (tr α) ρ` on the code; the constant of ANY
trace-preserving recovery is `tr α`; if moreover `P (Σ_a E_a† E_a) P = P` then `tr α = 1` and the
recovery is exact.
(4) Example: on `ℂ^(2^3)`, `codeP` is a nonzero orthogonal projection with range
`span {|000⟩, |111⟩}`; it satisfies `P X_a† X_b P = δ_ab P` for the errors `I, X₁, X₂, X₃`, and for
all weights `p ≥ 0`, `Σ p = 1`, the noise `ρ ↦ Σ_a p_a X_a ρ X_a†` is CPTP and some CPTP recovery is
exact on the code. -/
theorem Q0231_knill_laflamme_qec_conditions_complete {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    (∀ (C : Submodule ℂ H), C ≠ ⊥ → ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
        (E : ι → (H →ₗ[ℂ] H)),
      (Correctable (C.starProjection : H →ₗ[ℂ] H) E ↔
        KLCondition (C.starProjection : H →ₗ[ℂ] H) E) ∧
      (Correctable (C.starProjection : H →ₗ[ℂ] H) E → ∃ α : Matrix ι ι ℂ, α.PosSemidef ∧
        ∀ a b, (C.starProjection : H →ₗ[ℂ] H) ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ
          (C.starProjection : H →ₗ[ℂ] H) = α a b • (C.starProjection : H →ₗ[ℂ] H)) ∧
      (∀ α : Matrix ι ι ℂ, (∀ a b, (C.starProjection : H →ₗ[ℂ] H) ∘ₗ adjoint (E a) ∘ₗ E b ∘ₗ
          (C.starProjection : H →ₗ[ℂ] H) = α a b • (C.starProjection : H →ₗ[ℂ] H)) →
        α.PosSemidef ∧
        (∃ R : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H), IsCP R ∧ IsTP R ∧
          ∀ ρ : H →ₗ[ℂ] H, (C.starProjection : H →ₗ[ℂ] H) ∘ₗ ρ ∘ₗ
            (C.starProjection : H →ₗ[ℂ] H) = ρ → R (krausMap E ρ) = α.trace • ρ) ∧
        (∀ (R : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (c : ℂ), IsTP R →
          (∀ ρ : H →ₗ[ℂ] H, (C.starProjection : H →ₗ[ℂ] H) ∘ₗ ρ ∘ₗ
            (C.starProjection : H →ₗ[ℂ] H) = ρ → R (krausMap E ρ) = c • ρ) → c = α.trace) ∧
        ((C.starProjection : H →ₗ[ℂ] H) ∘ₗ (∑ a, adjoint (E a) ∘ₗ E a) ∘ₗ
            (C.starProjection : H →ₗ[ℂ] H) = (C.starProjection : H →ₗ[ℂ] H) →
          α.trace = 1 ∧ ∃ R : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H), IsCP R ∧ IsTP R ∧
            ∀ ρ : H →ₗ[ℂ] H, (C.starProjection : H →ₗ[ℂ] H) ∘ₗ ρ ∘ₗ
              (C.starProjection : H →ₗ[ℂ] H) = ρ → R (krausMap E ρ) = ρ))) ∧
    ((IsOrthProj codeP ∧ codeP ≠ 0 ∧
        LinearMap.range codeP = Submodule.span ℂ {ket c0, ket c1}) ∧
      (∀ a b : Fin 4, codeP ∘ₗ adjoint (permOp (bitFlip a)) ∘ₗ permOp (bitFlip b) ∘ₗ codeP =
        (if a = b then (1 : ℂ) else 0) • codeP) ∧
      (∀ p : Fin 4 → ℝ, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
        IsCP (krausMap (fun a => ((Real.sqrt (p a) : ℝ) : ℂ) • permOp (bitFlip a))) ∧
        IsTP (krausMap (fun a => ((Real.sqrt (p a) : ℝ) : ℂ) • permOp (bitFlip a))) ∧
        ∃ R : (EuclideanSpace ℂ (Fin 3 → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 → Bool)) →ₗ[ℂ]
            (EuclideanSpace ℂ (Fin 3 → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 → Bool)),
          IsCP R ∧ IsTP R ∧ ∀ ρ, codeP ∘ₗ ρ ∘ₗ codeP = ρ →
            R (krausMap (fun a => ((Real.sqrt (p a) : ℝ) : ℂ) • permOp (bitFlip a)) ρ) = ρ)) := by
  refine ⟨fun C hC ι _ _ E => ?_, ⟨codeP_props, bitFlip_KL, bitFlip_corrects⟩⟩
  have hP := (isOrthProj_starProjection C).1
  have hP0 := starProjection_ne_zero C hC
  refine ⟨kl_theorem _ hP hP0 E, fun h => kl_necessity _ hP E h, fun α hα => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact kl_alpha_posSemidef _ hP hP0 E α hα
  · exact kl_sufficiency _ hP hP0 E α hα
  · intro R c htp hc
    exact kl_constant _ hP hP0 E α hα R htp c hc
  · intro hTP
    exact ⟨kl_trace_one _ hP0 E α hα hTP, kl_exact_recovery _ hP hP0 E α hα hTP⟩

end W23Q0231

namespace W23Q0102

open scoped InnerProductSpace ComplexConjugate
open Real Filter Topology
open Complex (I)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## Setting -/

/-- `ψ'(t) = -(i/ħ) Hop (ψ t)` at every real time `t`; for `ħ ≠ 0` this is the time-dependent
equation `i ħ ψ'(t) = Hop (ψ t)` (`solvesSchrodinger_iff`), while for `ħ = 0` it says `ψ' = 0` since
`I / 0 = 0`. Here `Hop : H → H` is ANY map (no linearity, boundedness or continuity is assumed) and
`H` is any complex inner product space (completeness and finite dimension are not assumed). -/
def SolvesSchrodinger (Hop : H → H) (ħ : ℝ) (ψ : ℝ → H) : Prop :=
  ∀ t, HasDerivAt ψ ((-(I / (ħ : ℂ))) • Hop (ψ t)) t

/-- The Hamiltonian is symmetric along the orbit: `⟪Hop (ψ s), ψ t⟫ = ⟪ψ s, Hop (ψ t)⟫` for all
times `s`, `t`. Every symmetric linear map gives this (`orbitSymmetric_of_isSymmetric`), and so does
every symmetric operator defined only on a domain containing the orbit (`orbitSymmetric_of_domain`).
-/
def OrbitSymmetric (Hop : H → H) (ψ : ℝ → H) : Prop :=
  ∀ s t, ⟪Hop (ψ s), ψ t⟫_ℂ = ⟪ψ s, Hop (ψ t)⟫_ℂ

/-- A symmetric linear map (`⟪T x, y⟫ = ⟪x, T y⟫` for all `x`, `y`; bounded or not) is symmetric
along every curve. -/
theorem orbitSymmetric_of_isSymmetric (T : H →ₗ[ℂ] H) (hT : T.IsSymmetric) (ψ : ℝ → H) :
    OrbitSymmetric T ψ := fun s t => hT (ψ s) (ψ t)

/-- A symmetric operator `T` defined only on a submodule `D` (an unbounded Hamiltonian on its
domain): if the curve stays in `D` and `Hop` agrees with `T` on `D`, then `Hop` is symmetric along
the curve. -/
theorem orbitSymmetric_of_domain (D : Submodule ℂ H) (T : D →ₗ[ℂ] H)
    (hT : ∀ x y : D, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ) (Hop : H → H) (ψ : ℝ → H)
    (hD : ∀ t, ψ t ∈ D) (hHop : ∀ x : D, Hop x = T x) : OrbitSymmetric Hop ψ := by
  intro s t
  have h1 := hT ⟨ψ s, hD s⟩ ⟨ψ t, hD t⟩
  rw [← hHop ⟨ψ s, hD s⟩, ← hHop ⟨ψ t, hD t⟩] at h1
  exact h1

/-- The literal form `i ħ ψ' = Hop ψ`: for `ħ ≠ 0`, `SolvesSchrodinger Hop ħ ψ` holds iff at every
time `ψ` has a derivative `v` with `(i ħ) • v = Hop (ψ t)`. -/
theorem solvesSchrodinger_iff (Hop : H → H) {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : ℝ → H) :
    SolvesSchrodinger Hop ħ ψ ↔ ∀ t, ∃ v, HasDerivAt ψ v t ∧ (I * (ħ : ℂ)) • v = Hop (ψ t) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  constructor
  · intro h t
    refine ⟨_, h t, ?_⟩
    rw [smul_smul]
    have : I * (ħ : ℂ) * -(I / (ħ : ℂ)) = 1 := by
      field_simp
      rw [Complex.I_sq]; ring
    rw [this, one_smul]
  · intro h t
    obtain ⟨v, hv, hvH⟩ := h t
    have : v = (-(I / (ħ : ℂ))) • Hop (ψ t) := by
      rw [← hvH, smul_smul]
      have : -(I / (ħ : ℂ)) * (I * (ħ : ℂ)) = 1 := by
        field_simp
        rw [Complex.I_sq]; ring
      rw [this, one_smul]
    rw [← this]; exact hv

section Conservation

variable {Hop : H → H} {ħ : ℝ} {ψ : ℝ → H}

/-- Shift invariance of overlaps: `⟪ψ (s + τ), ψ (t + τ)⟫ = ⟪ψ s, ψ t⟫` for all real `s`, `t`, `τ`,
for every solution of `i ħ ψ' = Hop ψ` along which `Hop` is symmetric (any `ħ`, any inner product
space). -/
theorem inner_shift (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (s t τ : ℝ) :
    ⟪ψ (s + τ), ψ (t + τ)⟫_ℂ = ⟪ψ s, ψ t⟫_ℂ := by
  have hd : ∀ τ, HasDerivAt (fun τ => ⟪ψ (s + τ), ψ (t + τ)⟫_ℂ) 0 τ := by
    intro τ
    have h1 := (hψ (s + τ)).comp_const_add s τ
    have h2 := (hψ (t + τ)).comp_const_add t τ
    have h3 := h1.inner ℂ h2
    convert h3 using 1
    rw [inner_smul_right, inner_smul_left, hS]
    simp only [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    ring
  have := is_const_of_deriv_eq_zero (f := fun τ => ⟪ψ (s + τ), ψ (t + τ)⟫_ℂ)
    (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) τ 0
  simpa using this

/-- For every `ψ` with `SolvesSchrodinger Hop ħ ψ` (for `ħ ≠ 0`: a solution of `i ħ ψ' = Hop ψ`;
no condition on `ħ` is needed here) along which `Hop` is symmetric (`OrbitSymmetric Hop ψ`):
overlaps depend only on the time difference, `⟪ψ s, ψ t⟫ = ⟪ψ 0, ψ (t - s)⟫`. -/
theorem overlap_shift (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (s t : ℝ) :
    ⟪ψ s, ψ t⟫_ℂ = ⟪ψ 0, ψ (t - s)⟫_ℂ := by
  have := inner_shift hψ hS 0 (t - s) s
  simpa using this

/-- For every `ψ` with `SolvesSchrodinger Hop ħ ψ` (for `ħ ≠ 0`: a solution of `i ħ ψ' = Hop ψ`;
no condition on `ħ` is needed here) along which `Hop` is symmetric (`OrbitSymmetric Hop ψ`):
conservation of the norm, `‖ψ t‖ = ‖ψ 0‖` for every time `t`. -/
theorem norm_conserved (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (t : ℝ) :
    ‖ψ t‖ = ‖ψ 0‖ := by
  have h := inner_shift hψ hS 0 0 t
  simp only [zero_add] at h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (ψ t), norm_nonneg (ψ 0), sq_nonneg (‖ψ t‖ - ‖ψ 0‖),
    sq_nonneg (‖ψ t‖ + ‖ψ 0‖)]

/-- The energy pairing is real: `⟪ψ t, Hop (ψ t)⟫` equals its own real part. -/
theorem inner_energy_real (hS : OrbitSymmetric Hop ψ) (t : ℝ) :
    ⟪ψ t, Hop (ψ t)⟫_ℂ = ((⟪ψ t, Hop (ψ t)⟫_ℂ).re : ℂ) := by
  have h := hS t t
  rw [← inner_conj_symm] at h
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

/-- Conservation of the energy pairing: `⟪ψ t, Hop (ψ t)⟫ = ⟪ψ 0, Hop (ψ 0)⟫` for every `t`, for
every solution with `ħ ≠ 0` along which `Hop` is symmetric (no boundedness of `Hop` is used). -/
theorem energy_conserved (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (hħ : ħ ≠ 0)
    (t : ℝ) : ⟪ψ t, Hop (ψ t)⟫_ℂ = ⟪ψ 0, Hop (ψ 0)⟫_ℂ := by
  have hfun : (fun h : ℝ => ⟪ψ t, ψ (t + h)⟫_ℂ) = fun h => ⟪ψ 0, ψ h⟫_ℂ := by
    funext h
    have := inner_shift hψ hS 0 h t
    rw [zero_add, add_comm h t] at this
    exact this
  have d1 : HasDerivAt (fun h : ℝ => ⟪ψ t, ψ (t + h)⟫_ℂ)
      (⟪ψ t, (-(I / (ħ : ℂ))) • Hop (ψ t)⟫_ℂ) 0 := by
    have h2 := (hψ (t + 0)).comp_const_add t 0
    have h3 := (hasDerivAt_const (0 : ℝ) (ψ t)).inner ℂ h2
    simpa using h3
  have d0 : HasDerivAt (fun h : ℝ => ⟪ψ 0, ψ h⟫_ℂ)
      (⟪ψ 0, (-(I / (ħ : ℂ))) • Hop (ψ 0)⟫_ℂ) 0 := by
    have h3 := (hasDerivAt_const (0 : ℝ) (ψ 0)).inner ℂ (hψ 0)
    simpa using h3
  rw [hfun] at d1
  have := d1.unique d0
  rw [inner_smul_right, inner_smul_right] at this
  have hc : -(I / (ħ : ℂ)) ≠ 0 := by
    have : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    simp [this, Complex.I_ne_zero]
  exact mul_left_cancel₀ hc this

/-- For every `ψ` with `SolvesSchrodinger Hop ħ ψ` (for `ħ ≠ 0`: a solution of `i ħ ψ' = Hop ψ`;
no condition on `ħ` is needed here) along which `Hop` is symmetric (`OrbitSymmetric Hop ψ`):
`‖ψ (t + h) - ψ t‖ = ‖ψ h - ψ 0‖` for all `t`, `h`. -/
theorem norm_increment (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (t h : ℝ) :
    ‖ψ (t + h) - ψ t‖ = ‖ψ h - ψ 0‖ := by
  have e1 := norm_sub_sq (𝕜 := ℂ) (ψ (t + h)) (ψ t)
  have e2 := norm_sub_sq (𝕜 := ℂ) (ψ h) (ψ 0)
  have i1 : ⟪ψ (t + h), ψ t⟫_ℂ = ⟪ψ h, ψ 0⟫_ℂ := by
    have := inner_shift hψ hS h 0 t
    rw [zero_add, add_comm h t] at this
    exact this
  have n1 := norm_conserved hψ hS (t + h)
  have n2 := norm_conserved hψ hS t
  have n3 := norm_conserved hψ hS h
  have hsq : ‖ψ (t + h) - ψ t‖ ^ 2 = ‖ψ h - ψ 0‖ ^ 2 := by
    rw [e1, e2, i1, n1, n2, n3]
  nlinarith [norm_nonneg (ψ (t + h) - ψ t), norm_nonneg (ψ h - ψ 0),
    sq_nonneg (‖ψ (t + h) - ψ t‖ - ‖ψ h - ψ 0‖), sq_nonneg (‖ψ (t + h) - ψ t‖ + ‖ψ h - ψ 0‖)]

/-- For `ħ ≠ 0` and every solution `ψ` of `i ħ ψ' = Hop ψ` (`SolvesSchrodinger Hop ħ ψ`) along which
`Hop` is symmetric (`OrbitSymmetric Hop ψ`): conservation of `‖Hop (ψ t)‖`; the velocity has
constant length. -/
theorem norm_hop_conserved (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ)
    (hħ : ħ ≠ 0) (t : ℝ) : ‖Hop (ψ t)‖ = ‖Hop (ψ 0)‖ := by
  have lt := (hasDerivAt_iff_tendsto_slope_zero.mp (hψ t)).norm
  have l0 := (hasDerivAt_iff_tendsto_slope_zero.mp (hψ 0)).norm
  have hfun : (fun h : ℝ => ‖h⁻¹ • (ψ (t + h) - ψ t)‖) = fun h => ‖h⁻¹ • (ψ (0 + h) - ψ 0)‖ := by
    funext h
    rw [norm_smul, norm_smul, norm_increment hψ hS t h, zero_add]
  have := tendsto_nhds_unique (hfun ▸ lt) l0
  rw [norm_smul, norm_smul] at this
  have hc : ‖-(I / (ħ : ℂ))‖ ≠ 0 := by
    simp [hħ]
  exact mul_left_cancel₀ hc this

end Conservation

/-! ## Mean energy, energy spread, and their conservation -/

/-- Mean energy at time `t` for a unit vector `ψ t`: `E(t) = re ⟪ψ t, Hop (ψ t)⟫` (no normalization
by `‖ψ t‖²`). -/
noncomputable def meanEnergy (Hop : H → H) (ψ : ℝ → H) (t : ℝ) : ℝ := (⟪ψ t, Hop (ψ t)⟫_ℂ).re

/-- Energy spread at time `t`: `ΔE(t) = ‖Hop (ψ t) - E(t) ψ t‖` with `E(t)` the mean energy (for a
unit vector, with `Hop` symmetric along the orbit, `ΔE² = ‖Hop ψ‖² - E²`, the variance of the
energy; `energySpread_sq`). -/
noncomputable def energySpread (Hop : H → H) (ψ : ℝ → H) (t : ℝ) : ℝ :=
  ‖Hop (ψ t) - ((meanEnergy Hop ψ t : ℝ) : ℂ) • ψ t‖

section Spread

variable {Hop : H → H} {ħ : ℝ} {ψ : ℝ → H}

/-- Mean energy is conserved (`ħ ≠ 0`, orbit symmetry). -/
theorem meanEnergy_conserved (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ)
    (hħ : ħ ≠ 0) (t : ℝ) : meanEnergy Hop ψ t = meanEnergy Hop ψ 0 := by
  unfold meanEnergy; rw [energy_conserved hψ hS hħ t]

/-- `ΔE(t)² = ‖Hop (ψ t)‖² - 2 E(t)² + E(t)² ‖ψ t‖²` (orbit symmetry). -/
theorem energySpread_sq (hS : OrbitSymmetric Hop ψ) (t : ℝ) :
    energySpread Hop ψ t ^ 2 =
      ‖Hop (ψ t)‖ ^ 2 - 2 * meanEnergy Hop ψ t ^ 2 + meanEnergy Hop ψ t ^ 2 * ‖ψ t‖ ^ 2 := by
  unfold energySpread
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
  have h : ⟪Hop (ψ t), ψ t⟫_ℂ = ((meanEnergy Hop ψ t : ℝ) : ℂ) := by
    rw [hS t t]; exact inner_energy_real hS t
  rw [h, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, RCLike.re_to_complex,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Conservation of the energy spread: `ΔE(t) = ΔE(0)` for every `t` (`ħ ≠ 0`, orbit symmetry; no
boundedness of `Hop` and no completeness of `H` are used). -/
theorem energySpread_conserved (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ)
    (hħ : ħ ≠ 0) (t : ℝ) : energySpread Hop ψ t = energySpread Hop ψ 0 := by
  have h1 := energySpread_sq hS t
  have h0 := energySpread_sq hS 0
  rw [norm_hop_conserved hψ hS hħ t, meanEnergy_conserved hψ hS hħ t, norm_conserved hψ hS t] at h1
  have hsq : energySpread Hop ψ t ^ 2 = energySpread Hop ψ 0 ^ 2 := by rw [h1, h0]
  have a1 : 0 ≤ energySpread Hop ψ t := norm_nonneg _
  have a0 : 0 ≤ energySpread Hop ψ 0 := norm_nonneg _
  nlinarith [sq_nonneg (energySpread Hop ψ t - energySpread Hop ψ 0)]

/-- The energy fluctuation `Hop (ψ t) - E(t) ψ t` is orthogonal to `ψ t` when `‖ψ t‖ = 1`. -/
theorem inner_fluct (hS : OrbitSymmetric Hop ψ) (t : ℝ) (hn : ‖ψ t‖ = 1) :
    ⟪ψ t, Hop (ψ t) - ((meanEnergy Hop ψ t : ℝ) : ℂ) • ψ t⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  have := inner_energy_real hS t
  unfold meanEnergy
  rw [this]
  simp

end Spread

/-! ## Two inequalities in an inner product space -/

/-- For a unit vector `u`: `‖w - ⟪u, w⟫ u‖² = ‖w‖² - ‖⟪u, w⟫‖²`. -/
theorem norm_sub_proj_sq (u w : H) (hu : ‖u‖ = 1) :
    ‖w - ⟪u, w⟫_ℂ • u‖ ^ 2 = ‖w‖ ^ 2 - ‖⟪u, w⟫_ℂ‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hu, mul_one]
  rw [← inner_conj_symm w u, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
    Complex.ofReal_re]
  ring

/-- If `φ ⊥ v`, `‖u‖ = ‖v‖ = 1`, then `‖⟪u, φ⟫‖ ≤ √(1 - ‖⟪u, v⟫‖²) ‖φ‖`. -/
theorem inner_orth_bound (u v φ : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hφ : ⟪v, φ⟫_ℂ = 0) :
    ‖⟪u, φ⟫_ℂ‖ ≤ √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2) * ‖φ‖ := by
  have e : ⟪u, φ⟫_ℂ = ⟪u - ⟪v, u⟫_ℂ • v, φ⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, hφ, mul_zero, sub_zero]
  have hn : ‖u - ⟪v, u⟫_ℂ • v‖ = √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
    have := norm_sub_proj_sq v u hv
    rw [hu, norm_inner_symm v u, one_pow] at this
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  rw [e, ← hn]
  exact norm_inner_le_norm _ _

/-! ## The differential speed limit -/

section Speed

variable {Hop : H → H} {ħ : ℝ} {ψ : ℝ → H}

/-- Differential Mandelstam-Tamm inequality. For `0 < ħ`, `‖ψ 0‖ = 1`, every solution along which
`Hop` is symmetric: the survival probability `p(t) = ‖⟪ψ 0, ψ t⟫‖²` has a derivative `d` at every
`t` with `|d| ≤ (2 ΔE / ħ) ‖⟪ψ 0, ψ t⟫‖ √(1 - ‖⟪ψ 0, ψ t⟫‖²)`, where `ΔE = energySpread Hop ψ 0`. -/
theorem mt_differential (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (hħ : 0 < ħ)
    (h0 : ‖ψ 0‖ = 1) (t : ℝ) :
    ∃ d, HasDerivAt (fun s => ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2) d t ∧
      |d| ≤ 2 * energySpread Hop ψ 0 / ħ * ‖⟪ψ 0, ψ t⟫_ℂ‖ *
        √(1 - ‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2) := by
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hnt : ‖ψ t‖ = 1 := by rw [norm_conserved hψ hS t, h0]
  have ha := (hasDerivAt_const t (ψ 0)).inner ℂ (hψ t)
  simp only [inner_zero_left, add_zero] at ha
  refine ⟨_, ha.norm_sq, ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = meanEnergy Hop ψ t := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : H, φ = Hop (ψ t) - (E : ℂ) • ψ t := ⟨_, rfl⟩
  have hφorth : ⟪ψ t, φ⟫_ℂ = 0 := by rw [hφ, hE]; exact inner_fluct hS t hnt
  have hφn : ‖φ‖ = energySpread Hop ψ 0 := by
    rw [← energySpread_conserved hψ hS hħ0 t, hφ, hE]; rfl
  obtain ⟨a, ha'⟩ : ∃ a : ℂ, a = ⟪ψ 0, ψ t⟫_ℂ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟪ψ 0, φ⟫_ℂ := ⟨_, rfl⟩
  have hH : Hop (ψ t) = (E : ℂ) • ψ t + φ := by rw [hφ]; abel
  have hder : ⟪ψ 0, (-(I / (ħ : ℂ))) • Hop (ψ t)⟫_ℂ = -(I / (ħ : ℂ)) * ((E : ℂ) * a + z) := by
    rw [inner_smul_right, hH, inner_add_right, inner_smul_right, ← ha', ← hz]
  rw [← ha', hder, Complex.inner]
  have hm := Complex.mul_conj a
  have key : -(I / (ħ : ℂ)) * ((E : ℂ) * a + z) * (starRingEnd ℂ) a =
      -(I / (ħ : ℂ)) * z * (starRingEnd ℂ) a + I * (((-(E * Complex.normSq a / ħ)) : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(I / (ħ : ℂ)) * (E : ℂ)) * hm
  rw [key, Complex.add_re]
  have hre0 : (I * (((-(E * Complex.normSq a / ħ)) : ℝ) : ℂ)).re = 0 := by simp
  rw [hre0, add_zero]
  have hbound : ‖z‖ ≤ √(1 - ‖a‖ ^ 2) * energySpread Hop ψ 0 := by
    rw [hz, ha', ← hφn]; exact inner_orth_bound (ψ 0) (ψ t) φ h0 hnt hφorth
  have hnorm : ‖-(I / (ħ : ℂ)) * z * (starRingEnd ℂ) a‖ = ‖z‖ * ‖a‖ / ħ := by
    rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hħ]
    ring
  have h1 := Complex.abs_re_le_norm (-(I / (ħ : ℂ)) * z * (starRingEnd ℂ) a)
  rw [hnorm] at h1
  have hsq : 0 ≤ √(1 - ‖a‖ ^ 2) := Real.sqrt_nonneg _
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
  rw [abs_mul, abs_two]
  calc 2 * |(-(I / (ħ : ℂ)) * z * (starRingEnd ℂ) a).re| ≤ 2 * (‖z‖ * ‖a‖ / ħ) := by linarith
    _ ≤ 2 * (√(1 - ‖a‖ ^ 2) * energySpread Hop ψ 0 * ‖a‖ / ħ) := by
        gcongr
    _ = 2 * energySpread Hop ψ 0 / ħ * ‖a‖ * √(1 - ‖a‖ ^ 2) := by ring

end Speed

/-! ## A comparison lemma for the angle -/

/-- Scalar comparison. Let `f` be differentiable on `ℝ` with derivative `f'`, `f ≤ 1`, `f 0 = 0`,
and `|f' t| ≤ 2 c √(f t (1 - f t))` for all `t` (with `Real.sqrt`, which is `0` on negative
arguments), with `0 ≤ c`. Then `f t ≤ sin (c t)²` for every `t ≥ 0` with `c t ≤ π / 2`. -/
theorem sin_sq_comparison {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hhi : ∀ t, f t ≤ 1)
    (hb : ∀ t, |f' t| ≤ 2 * c * √(f t * (1 - f t))) {t : ℝ} (ht : 0 ≤ t) (hct : c * t ≤ π / 2) :
    f t ≤ sin (c * t) ^ 2 := by
  rcases eq_or_lt_of_le hct with heq | hlt
  · rw [heq, sin_pi_div_two, one_pow]; exact hhi t
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hcont : ContinuousAt (fun s => sin s ^ 2) (c * t) := (continuous_sin.pow 2).continuousAt
  have hev : ∀ᶠ s in 𝓝 (c * t), sin s ^ 2 < sin (c * t) ^ 2 + ε :=
    hcont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨s', hs'1, hs'2⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hlt)).exists
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (s' - c * t) / (2 * (c + 1)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; apply div_pos <;> [linarith [hs'2.1]; linarith]
  have hcδ : c * (t + δ) < s' := by
    have h2 : c * δ < s' - c * t := by
      rw [hδ, mul_div_assoc']
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [hs'2.1]
    linarith
  have htδ : 0 < t + δ := by linarith
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = s' / (t + δ) := ⟨_, rfl⟩
  have hcc' : c < c' := by rw [hc', lt_div_iff₀ htδ]; linarith
  have hc'pos : 0 < c' := lt_of_le_of_lt hc hcc'
  have hs'eq : c' * (t + δ) = s' := by rw [hc']; field_simp
  have hB : ∀ x, HasDerivAt (fun x => sin (c' * (x + δ)) ^ 2)
      (2 * sin (c' * (x + δ)) * (cos (c' * (x + δ)) * c')) x := by
    intro x
    have h1 : HasDerivAt (fun x => c' * (x + δ)) c' x := by
      simpa using ((hasDerivAt_id x).add_const δ).const_mul c'
    have h2 := (h1.sin).pow 2
    convert h2 using 1
    simp
  have key := image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := f') (a := 0) (b := t)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
    (B := fun x => sin (c' * (x + δ)) ^ 2)
    (B' := fun x => 2 * sin (c' * (x + δ)) * (cos (c' * (x + δ)) * c'))
    (by rw [hf0]; positivity) hB ?_ (x := t) ⟨ht, le_refl t⟩
  · have hsin : sin (c' * (t + δ)) ^ 2 = sin s' ^ 2 := by rw [hs'eq]
    simp only at key
    linarith [hs'1]
  · intro x hx hfx
    simp only at hfx ⊢
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = c' * (x + δ) := ⟨_, rfl⟩
    rw [← hs] at hfx ⊢
    have hs0 : 0 < s := by rw [hs]; exact mul_pos hc'pos (by linarith [hx.1])
    have hs1 : s < π / 2 := by
      have : c' * (x + δ) < c' * (t + δ) := by
        apply mul_lt_mul_of_pos_left _ hc'pos; linarith [hx.2]
      rw [hs]; linarith [hs'2.2]
    have hsin : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [pi_pos])
    have hcos : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hs1⟩
    have hsq : √(f x * (1 - f x)) = sin s * cos s := by
      rw [hfx, ← cos_sq', ← mul_pow]
      exact Real.sqrt_sq (by positivity)
    have hsc := mul_pos hsin hcos
    calc f' x ≤ |f' x| := le_abs_self _
      _ ≤ 2 * c * √(f x * (1 - f x)) := hb x
      _ = 2 * c * (sin s * cos s) := by rw [hsq]
      _ < 2 * c' * (sin s * cos s) := by nlinarith
      _ = 2 * sin s * (cos s * c') := by ring

/-! ## The Mandelstam-Tamm bound -/

section MT

variable {Hop : H → H} {ħ : ℝ} {ψ : ℝ → H}

/-- For every `ψ` with `SolvesSchrodinger Hop ħ ψ` (for `ħ ≠ 0`: a solution of `i ħ ψ' = Hop ψ`;
no condition on `ħ` is needed here) along which `Hop` is symmetric (`OrbitSymmetric Hop ψ`):
survival amplitudes at opposite times have equal size, `‖⟪ψ 0, ψ (-t)⟫‖ = ‖⟪ψ 0, ψ t⟫‖`. -/
theorem norm_overlap_neg (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (t : ℝ) :
    ‖⟪ψ 0, ψ (-t)⟫_ℂ‖ = ‖⟪ψ 0, ψ t⟫_ℂ‖ := by
  have := overlap_shift hψ hS t 0
  rw [zero_sub] at this
  rw [← this, norm_inner_symm]

/-- For every `ψ` with `SolvesSchrodinger Hop ħ ψ` (for `ħ ≠ 0`: a solution of `i ħ ψ' = Hop ψ`;
no condition on `ħ` is needed here) along which `Hop` is symmetric (`OrbitSymmetric Hop ψ`): the
survival amplitude has size at most one, `‖⟪ψ 0, ψ t⟫‖ ≤ 1`, when `‖ψ 0‖ = 1`. -/
theorem norm_overlap_le_one (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ)
    (h0 : ‖ψ 0‖ = 1) (t : ℝ) : ‖⟪ψ 0, ψ t⟫_ℂ‖ ≤ 1 := by
  have := norm_inner_le_norm (𝕜 := ℂ) (ψ 0) (ψ t)
  rw [norm_conserved hψ hS t, h0, one_mul] at this
  exact this

/-- Mandelstam-Tamm survival bound, any complex inner product space, any `Hop : H → H` symmetric
along the orbit, any solution of `i ħ ψ' = Hop ψ` with `0 < ħ`, `‖ψ 0‖ = 1`: for every real `t` with
`ΔE |t| / ħ ≤ π / 2` (where `ΔE = energySpread Hop ψ 0`), `cos (ΔE |t| / ħ) ≤ ‖⟪ψ 0, ψ t⟫‖`. -/
theorem mt_survival (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (hħ : 0 < ħ)
    (h0 : ‖ψ 0‖ = 1) (t : ℝ) (ht : energySpread Hop ψ 0 * |t| / ħ ≤ π / 2) :
    cos (energySpread Hop ψ 0 * |t| / ħ) ≤ ‖⟪ψ 0, ψ t⟫_ℂ‖ := by
  have habs : ‖⟪ψ 0, ψ t⟫_ℂ‖ = ‖⟪ψ 0, ψ |t|⟫_ℂ‖ := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, norm_overlap_neg hψ hS t]
  rw [habs]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = |t| := ⟨_, rfl⟩
  rw [← hτ] at ht ⊢
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact abs_nonneg t
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = energySpread Hop ψ 0 / ħ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (norm_nonneg _) hħ.le
  have hcτ : c * τ = energySpread Hop ψ 0 * τ / ħ := by rw [hc]; ring
  let f : ℝ → ℝ := fun s => 1 - ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2
  have hd := fun s => mt_differential hψ hS hħ h0 s
  choose d hd1 hd2 using hd
  have hf : ∀ s, HasDerivAt f (-d s) s := fun s => (hd1 s).const_sub 1
  have hf0 : f 0 = 0 := by
    simp only [f]
    rw [inner_self_eq_norm_sq_to_K, h0]; simp
  have hhi : ∀ s, f s ≤ 1 := by
    intro s; simp only [f]; nlinarith [norm_nonneg ⟪ψ 0, ψ s⟫_ℂ]
  have hb : ∀ s, |-d s| ≤ 2 * c * √(f s * (1 - f s)) := by
    intro s
    rw [abs_neg]
    have e : √(f s * (1 - f s)) = ‖⟪ψ 0, ψ s⟫_ℂ‖ * √(1 - ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2) := by
      simp only [f]
      rw [show (1 - (1 - ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2)) = ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2 by ring, mul_comm,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [e, hc]
    have := hd2 s
    calc |d s| ≤ 2 * energySpread Hop ψ 0 / ħ * ‖⟪ψ 0, ψ s⟫_ℂ‖ *
          √(1 - ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2) := this
      _ = 2 * (energySpread Hop ψ 0 / ħ) *
          (‖⟪ψ 0, ψ s⟫_ℂ‖ * √(1 - ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2)) := by ring
  have hcmp := sin_sq_comparison hc0 hf hf0 hhi hb hτ0 (by rw [hcτ]; exact ht)
  simp only [f] at hcmp
  rw [hcτ] at hcmp
  have hcos : cos (energySpread Hop ψ 0 * τ / ħ) ^ 2 ≤ ‖⟪ψ 0, ψ τ⟫_ℂ‖ ^ 2 := by
    rw [cos_sq']; linarith
  nlinarith [norm_nonneg ⟪ψ 0, ψ τ⟫_ℂ, sq_nonneg (cos (energySpread Hop ψ 0 * τ / ħ) -
    ‖⟪ψ 0, ψ τ⟫_ℂ‖)]

/-- Angle form, valid for EVERY real `t`: `arccos ‖⟪ψ 0, ψ t⟫‖ ≤ ΔE |t| / ħ` (same hypotheses as
`mt_survival`). -/
theorem mt_angle (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (hħ : 0 < ħ)
    (h0 : ‖ψ 0‖ = 1) (t : ℝ) :
    arccos ‖⟪ψ 0, ψ t⟫_ℂ‖ ≤ energySpread Hop ψ 0 * |t| / ħ := by
  have hx0 : 0 ≤ energySpread Hop ψ 0 * |t| / ħ :=
    div_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg t)) hħ.le
  rcases le_or_gt (energySpread Hop ψ 0 * |t| / ħ) (π / 2) with h | h
  · have := mt_survival hψ hS hħ h0 t h
    calc arccos ‖⟪ψ 0, ψ t⟫_ℂ‖ ≤ arccos (cos (energySpread Hop ψ 0 * |t| / ħ)) :=
          arccos_le_arccos this
      _ = energySpread Hop ψ 0 * |t| / ħ := arccos_cos hx0 (by linarith [pi_pos])
  · have : arccos ‖⟪ψ 0, ψ t⟫_ℂ‖ ≤ π / 2 := arccos_le_pi_div_two.mpr (norm_nonneg _)
    linarith

/-- Orthogonalization time. Same hypotheses as `mt_survival`; if `⟪ψ 0, ψ T⟫ = 0` then the energy
spread is positive and `π ħ / (2 ΔE) ≤ |T|`. -/
theorem mt_orthogonal_time (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ)
    (hħ : 0 < ħ) (h0 : ‖ψ 0‖ = 1) {T : ℝ} (hT : ⟪ψ 0, ψ T⟫_ℂ = 0) :
    0 < energySpread Hop ψ 0 ∧ π * ħ / (2 * energySpread Hop ψ 0) ≤ |T| := by
  have hx0 : 0 ≤ energySpread Hop ψ 0 * |T| / ħ :=
    div_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg T)) hħ.le
  have hge : π / 2 ≤ energySpread Hop ψ 0 * |T| / ħ := by
    by_contra hlt
    push_neg at hlt
    have := mt_survival hψ hS hħ h0 T hlt.le
    rw [hT, norm_zero] at this
    have hpos : 0 < cos (energySpread Hop ψ 0 * |T| / ħ) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
    linarith
  have hpos : 0 < energySpread Hop ψ 0 := by
    rcases eq_or_lt_of_le (norm_nonneg (Hop (ψ 0) - ((meanEnergy Hop ψ 0 : ℝ) : ℂ) • ψ 0)) with
      h | h
    · exfalso
      have h' : energySpread Hop ψ 0 = 0 := h.symm
      rw [h', zero_mul, zero_div] at hge
      linarith [pi_pos]
    · exact h
  refine ⟨hpos, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ hħ] at hge
  nlinarith [hge]

end MT

/-! ## Evolution rate of an observable -/

/-- A self-pairing `⟪x, T x⟫` is real when `⟪T x, x⟫ = ⟪x, T x⟫`. -/
theorem inner_self_real_of_symm (T : H → H) (x : H) (h : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ) :
    ⟪x, T x⟫_ℂ = ((⟪x, T x⟫_ℂ).re : ℂ) := by
  rw [← inner_conj_symm] at h
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

/-- Spread of an observable `A` at time `t`: `ΔA(t) = ‖A (ψ t) - ⟨A⟩(t) ψ t‖` where
`⟨A⟩(t) = re ⟪ψ t, A (ψ t)⟫`. -/
noncomputable def obsSpread (A : H →L[ℂ] H) (ψ : ℝ → H) (t : ℝ) : ℝ :=
  ‖A (ψ t) - (((⟪ψ t, A (ψ t)⟫_ℂ).re : ℝ) : ℂ) • ψ t‖

section Observable

variable {Hop : H → H} {ħ : ℝ} {ψ : ℝ → H}

/-- Rate of change of an expectation value. Hypotheses: `ψ` solves `i ħ ψ' = Hop ψ` with `0 < ħ`,
`Hop` is symmetric along the orbit, `‖ψ 0‖ = 1`, and `A` is a continuous linear map with
`⟪A x, y⟫ = ⟪x, A y⟫` for all `x`, `y`. Then `t ↦ ⟨A⟩(t)` has derivative
`d = -(2/ħ) im ⟪Hop (ψ t), A (ψ t)⟫` and `|d| ≤ (2/ħ) ΔE ΔA(t)` (`ΔE = energySpread Hop ψ 0`). -/
theorem observable_rate (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ) (hħ : 0 < ħ)
    (h0 : ‖ψ 0‖ = 1) (A : H →L[ℂ] H) (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (t : ℝ) :
    HasDerivAt (fun s => (⟪ψ s, A (ψ s)⟫_ℂ).re) (-(2 / ħ) * (⟪Hop (ψ t), A (ψ t)⟫_ℂ).im) t ∧
      |-(2 / ħ) * (⟪Hop (ψ t), A (ψ t)⟫_ℂ).im| ≤
        2 / ħ * energySpread Hop ψ 0 * obsSpread A ψ t := by
  have hħ0 : ħ ≠ 0 := hħ.ne'
  constructor
  · have hAψ : HasDerivAt (fun s => A (ψ s)) (A ((-(I / (ħ : ℂ))) • Hop (ψ t))) t := by
      have := ((A.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t (hψ t)
      simpa using this
    have hin := (hψ t).inner ℂ hAψ
    have hre := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hin
    convert hre using 1
    simp only [Complex.reCLM_apply, map_smul, inner_smul_right, inner_smul_left]
    rw [← hA (ψ t) (Hop (ψ t)), ← inner_conj_symm (A (ψ t)) (Hop (ψ t))]
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟪Hop (ψ t), A (ψ t)⟫_ℂ := ⟨_, rfl⟩
    rw [← hw]
    simp only [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.add_re,
      Complex.neg_re, Complex.mul_re, Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_im,
      Complex.normSq_ofReal]
    field_simp
    ring
  · obtain ⟨E, hE⟩ : ∃ E : ℝ, E = meanEnergy Hop ψ t := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (⟪ψ t, A (ψ t)⟫_ℂ).re := ⟨_, rfl⟩
    have hnt : ‖ψ t‖ = 1 := by rw [norm_conserved hψ hS t, h0]
    have hHr : ⟪Hop (ψ t), ψ t⟫_ℂ = (E : ℂ) := by
      rw [hS t t, hE]; exact inner_energy_real hS t
    have hAr : ⟪ψ t, A (ψ t)⟫_ℂ = (a : ℂ) := by
      rw [ha]; exact inner_self_real_of_symm A (ψ t) (hA (ψ t) (ψ t))
    have hfl : ⟪Hop (ψ t) - (E : ℂ) • ψ t, A (ψ t) - (a : ℂ) • ψ t⟫_ℂ =
        ⟪Hop (ψ t), A (ψ t)⟫_ℂ - ((E * a : ℝ) : ℂ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
        inner_smul_left, inner_smul_right, hHr, hAr, inner_self_eq_norm_sq_to_K, hnt]
      simp only [Complex.conj_ofReal]
      push_cast
      ring
    have him : (⟪Hop (ψ t), A (ψ t)⟫_ℂ).im =
        (⟪Hop (ψ t) - (E : ℂ) • ψ t, A (ψ t) - (a : ℂ) • ψ t⟫_ℂ).im := by
      rw [hfl, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hΔE : ‖Hop (ψ t) - (E : ℂ) • ψ t‖ = energySpread Hop ψ 0 := by
      rw [← energySpread_conserved hψ hS hħ0 t, hE]; rfl
    have hΔA : ‖A (ψ t) - (a : ℂ) • ψ t‖ = obsSpread A ψ t := by rw [ha]; rfl
    rw [him, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / ħ), mul_assoc]
    gcongr
    calc |(⟪Hop (ψ t) - (E : ℂ) • ψ t, A (ψ t) - (a : ℂ) • ψ t⟫_ℂ).im|
        ≤ ‖⟪Hop (ψ t) - (E : ℂ) • ψ t, A (ψ t) - (a : ℂ) • ψ t⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖Hop (ψ t) - (E : ℂ) • ψ t‖ * ‖A (ψ t) - (a : ℂ) • ψ t‖ := norm_inner_le_norm _ _
      _ = energySpread Hop ψ 0 * obsSpread A ψ t := by rw [hΔE, hΔA]

/-- Mandelstam-Tamm time-energy relation for an observable. Same hypotheses as `observable_rate`; if
`d` is the derivative of `⟨A⟩` at `t` and `d ≠ 0`, then the characteristic time
`τ_A = ΔA(t) / |d|` satisfies `ħ / 2 ≤ ΔE τ_A`. -/
theorem mt_observable_time (hψ : SolvesSchrodinger Hop ħ ψ) (hS : OrbitSymmetric Hop ψ)
    (hħ : 0 < ħ) (h0 : ‖ψ 0‖ = 1) (A : H →L[ℂ] H) (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (t d : ℝ)
    (hd : HasDerivAt (fun s => (⟪ψ s, A (ψ s)⟫_ℂ).re) d t) (hd0 : d ≠ 0) :
    ħ / 2 ≤ energySpread Hop ψ 0 * (obsSpread A ψ t / |d|) := by
  obtain ⟨h1, h2⟩ := observable_rate hψ hS hħ h0 A hA t
  rw [← hd.unique h1] at h2
  have hdpos : 0 < |d| := abs_pos.mpr hd0
  rw [← mul_div_assoc, le_div_iff₀ hdpos]
  have : |d| * ħ ≤ 2 * energySpread Hop ψ 0 * obsSpread A ψ t := by
    have := mul_le_mul_of_nonneg_right h2 hħ.le
    calc |d| * ħ ≤ 2 / ħ * energySpread Hop ψ 0 * obsSpread A ψ t * ħ := this
      _ = 2 * energySpread Hop ψ 0 * obsSpread A ψ t := by field_simp
  linarith

end Observable

/-! ## Exact saturation: the balanced two-level superposition -/

section Witness

variable (e₀ e₁ : H) (E₀ E₁ ħ : ℝ)

/-- Two-level Hamiltonian `E₀ |e₀⟩⟨e₀| + E₁ |e₁⟩⟨e₁|` (a linear map `H → H`). -/
noncomputable def twoLevelH : H →ₗ[ℂ] H :=
  (E₀ : ℂ) • (innerₛₗ ℂ e₀).smulRight e₀ + (E₁ : ℂ) • (innerₛₗ ℂ e₁).smulRight e₁

/-- Phase factor `exp (-i E t / ħ)`, written `exp ((-(E t / ħ)) i)` (Lean division: at `ħ = 0` the
exponent is `0`, so the phase is `1`; the physical reading needs `ħ ≠ 0`). -/
noncomputable def phase (E ħ t : ℝ) : ℂ := Complex.exp (((-(E * t / ħ) : ℝ) : ℂ) * I)

/-- The balanced superposition `ψ(t) = (e^{-i E₀ t/ħ} e₀ + e^{-i E₁ t/ħ} e₁) / √2` (phases as in
`phase`; at `ħ = 0` both phases are `1`). -/
noncomputable def twoLevelψ (t : ℝ) : H :=
  (((√2)⁻¹ : ℝ) * phase E₀ ħ t : ℂ) • e₀ + (((√2)⁻¹ : ℝ) * phase E₁ ħ t : ℂ) • e₁

theorem twoLevelH_apply (x : H) :
    twoLevelH e₀ e₁ E₀ E₁ x = ((E₀ : ℂ) * ⟪e₀, x⟫_ℂ) • e₀ + ((E₁ : ℂ) * ⟪e₁, x⟫_ℂ) • e₁ := by
  simp only [twoLevelH, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, smul_smul]

/-- The two-level Hamiltonian is symmetric. -/
theorem twoLevelH_isSymmetric : (twoLevelH e₀ e₁ E₀ E₁).IsSymmetric := by
  intro x y
  rw [twoLevelH_apply, twoLevelH_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, inner_conj_symm, inner_conj_symm]
  ring

theorem phase_hasDerivAt (E t : ℝ) :
    HasDerivAt (fun t => phase E ħ t) (phase E ħ t * (((-(E / ħ)) : ℝ) * I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((-(E * t / ħ) : ℝ) : ℂ) * I) (((-(E / ħ)) : ℝ) * I) t := by
    have h0 : HasDerivAt (fun t : ℝ => -(E * t / ħ)) (-(E / ħ)) t := by
      have := ((hasDerivAt_id t).const_mul (E / ħ)).neg
      convert this using 1
      · funext s; simp only [Pi.neg_apply, id]; ring
      · ring
    exact h0.ofReal_comp.mul_const I
  exact h1.cexp

theorem norm_phase (E t : ℝ) : ‖phase E ħ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

variable {e₀ e₁}

/-- Inner products of two-term combinations of an orthonormal pair. -/
theorem inner_two (ho : Orthonormal ℂ ![e₀, e₁]) (a₀ a₁ b₀ b₁ : ℂ) :
    ⟪a₀ • e₀ + a₁ • e₁, b₀ • e₀ + b₁ • e₁⟫_ℂ =
      (starRingEnd ℂ) a₀ * b₀ + (starRingEnd ℂ) a₁ * b₁ := by
  have hi := orthonormal_iff_ite.mp ho
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by simpa using hi 0 0
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by simpa using hi 1 1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by simpa using hi 0 1
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by simpa using hi 1 0
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h00, h11, h01,
    h10]
  ring

end Witness

section WitnessResults

variable {e₀ e₁ : H} {E₀ E₁ ħ : ℝ}

theorem inner_e₀_two (ho : Orthonormal ℂ ![e₀, e₁]) (a₀ a₁ : ℂ) :
    ⟪e₀, a₀ • e₀ + a₁ • e₁⟫_ℂ = a₀ := by
  have := inner_two ho 1 0 a₀ a₁
  simpa using this

theorem inner_e₁_two (ho : Orthonormal ℂ ![e₀, e₁]) (a₀ a₁ : ℂ) :
    ⟪e₁, a₀ • e₀ + a₁ • e₁⟫_ℂ = a₁ := by
  have := inner_two ho 0 1 a₀ a₁
  simpa using this

/-- The balanced superposition solves `i ħ ψ' = twoLevelH ψ` (orthonormal `e₀`, `e₁`, `ħ ≠ 0`). -/
theorem twoLevel_solves (ho : Orthonormal ℂ ![e₀, e₁]) (hħ : ħ ≠ 0) :
    SolvesSchrodinger (twoLevelH e₀ e₁ E₀ E₁) ħ (twoLevelψ e₀ e₁ E₀ E₁ ħ) := by
  intro t
  have d0 := ((phase_hasDerivAt ħ E₀ t).const_mul (((√2)⁻¹ : ℝ) : ℂ)).smul_const e₀
  have d1 := ((phase_hasDerivAt ħ E₁ t).const_mul (((√2)⁻¹ : ℝ) : ℂ)).smul_const e₁
  have d := d0.add d1
  unfold twoLevelψ
  convert d using 1
  rw [twoLevelH_apply, inner_e₀_two ho, inner_e₁_two ho, smul_add, smul_smul, smul_smul]
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  congr 2
  · push_cast; field_simp
  · push_cast; field_simp

theorem twoLevel_inner (ho : Orthonormal ℂ ![e₀, e₁]) (s t : ℝ) :
    ⟪twoLevelψ e₀ e₁ E₀ E₁ ħ s, twoLevelψ e₀ e₁ E₀ E₁ ħ t⟫_ℂ =
      (1 / 2 : ℂ) * ((starRingEnd ℂ) (phase E₀ ħ s) * phase E₀ ħ t +
        (starRingEnd ℂ) (phase E₁ ħ s) * phase E₁ ħ t) := by
  unfold twoLevelψ
  rw [inner_two ho]
  have h2 : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  simp only [map_mul, Complex.conj_ofReal]
  linear_combination ((starRingEnd ℂ) (phase E₀ ħ s) * phase E₀ ħ t +
    (starRingEnd ℂ) (phase E₁ ħ s) * phase E₁ ħ t) * h2

theorem phase_zero (E : ℝ) : phase E ħ 0 = 1 := by simp [phase]

theorem twoLevel_norm (ho : Orthonormal ℂ ![e₀, e₁]) : ‖twoLevelψ e₀ e₁ E₀ E₁ ħ 0‖ = 1 := by
  have h := twoLevel_inner (E₀ := E₀) (E₁ := E₁) (ħ := ħ) ho 0 0
  rw [phase_zero, phase_zero] at h
  simp only [map_one, mul_one] at h
  have h' : ‖twoLevelψ e₀ e₁ E₀ E₁ ħ 0‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h]; norm_num
  have hn := norm_nonneg (twoLevelψ e₀ e₁ E₀ E₁ ħ 0)
  nlinarith [sq_nonneg (‖twoLevelψ e₀ e₁ E₀ E₁ ħ 0‖ - 1)]

theorem twoLevelψ_zero : twoLevelψ e₀ e₁ E₀ E₁ ħ 0 =
    (((√2)⁻¹ : ℝ) : ℂ) • e₀ + (((√2)⁻¹ : ℝ) : ℂ) • e₁ := by
  simp [twoLevelψ, phase_zero]

theorem sqrt2_inv_sq : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

/-- Mean energy of the balanced superposition: `(E₀ + E₁) / 2`. -/
theorem twoLevel_meanEnergy (ho : Orthonormal ℂ ![e₀, e₁]) :
    meanEnergy (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0 = (E₀ + E₁) / 2 := by
  unfold meanEnergy
  rw [twoLevelψ_zero, twoLevelH_apply, inner_e₀_two ho, inner_e₁_two ho, inner_two ho]
  simp only [Complex.conj_ofReal]
  have h2 := sqrt2_inv_sq
  have : (((√2)⁻¹ : ℝ) : ℂ) * ((E₀ : ℂ) * (((√2)⁻¹ : ℝ) : ℂ)) +
      (((√2)⁻¹ : ℝ) : ℂ) * ((E₁ : ℂ) * (((√2)⁻¹ : ℝ) : ℂ)) = (((E₀ + E₁) / 2 : ℝ) : ℂ) := by
    push_cast at h2 ⊢
    linear_combination ((E₀ : ℂ) + E₁) * h2
  rw [this, Complex.ofReal_re]

/-- Energy spread of the balanced superposition: `|E₁ - E₀| / 2`. -/
theorem twoLevel_energySpread (ho : Orthonormal ℂ ![e₀, e₁]) :
    energySpread (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0 = |E₁ - E₀| / 2 := by
  unfold energySpread
  rw [twoLevel_meanEnergy ho, twoLevelψ_zero, twoLevelH_apply, inner_e₀_two ho, inner_e₁_two ho]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((√2)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hc]
  have hv : ((E₀ : ℂ) * c) • e₀ + ((E₁ : ℂ) * c) • e₁ - (((E₀ + E₁) / 2 : ℝ) : ℂ) • (c • e₀ + c • e₁) =
      (c * (((E₀ - E₁) / 2 : ℝ) : ℂ)) • e₀ + (c * (((E₁ - E₀) / 2 : ℝ) : ℂ)) • e₁ := by
    rw [smul_add, smul_smul, smul_smul]
    have e1 : ((E₀ : ℂ) * c) • e₀ - ((((E₀ + E₁) / 2 : ℝ) : ℂ) * c) • e₀ =
        (c * (((E₀ - E₁) / 2 : ℝ) : ℂ)) • e₀ := by
      rw [← sub_smul]; congr 1; push_cast; ring
    have e2 : ((E₁ : ℂ) * c) • e₁ - ((((E₀ + E₁) / 2 : ℝ) : ℂ) * c) • e₁ =
        (c * (((E₁ - E₀) / 2 : ℝ) : ℂ)) • e₁ := by
      rw [← sub_smul]; congr 1; push_cast; ring
    rw [← e1, ← e2]; abel
  rw [hv]
  have hsq : ‖(c * (((E₀ - E₁) / 2 : ℝ) : ℂ)) • e₀ + (c * (((E₁ - E₀) / 2 : ℝ) : ℂ)) • e₁‖ ^ 2 =
      ((E₁ - E₀) / 2) ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, inner_two ho]
    simp only [map_mul, Complex.conj_ofReal, hc]
    have hs : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have e : ((((√2)⁻¹ : ℝ) : ℂ) * (((E₀ - E₁) / 2 : ℝ) : ℂ)) *
        ((((√2)⁻¹ : ℝ) : ℂ) * (((E₀ - E₁) / 2 : ℝ) : ℂ)) +
        ((((√2)⁻¹ : ℝ) : ℂ) * (((E₁ - E₀) / 2 : ℝ) : ℂ)) *
        ((((√2)⁻¹ : ℝ) : ℂ) * (((E₁ - E₀) / 2 : ℝ) : ℂ)) =
        ((((√2)⁻¹ * (√2)⁻¹) * (2 * ((E₁ - E₀) / 2) ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, RCLike.re_to_complex, Complex.ofReal_re, hs]
    ring
  have hn := norm_nonneg ((c * (((E₀ - E₁) / 2 : ℝ) : ℂ)) • e₀ + (c * (((E₁ - E₀) / 2 : ℝ) : ℂ)) • e₁)
  have ha : 0 ≤ |E₁ - E₀| / 2 := by positivity
  have hsq' : (|E₁ - E₀| / 2) ^ 2 = ((E₁ - E₀) / 2) ^ 2 := by rw [div_pow, sq_abs, div_pow]
  nlinarith [sq_nonneg (‖(c * (((E₀ - E₁) / 2 : ℝ) : ℂ)) • e₀ + (c * (((E₁ - E₀) / 2 : ℝ) : ℂ)) • e₁‖
    - |E₁ - E₀| / 2)]

/-- The survival amplitude of the balanced superposition (orthonormal `e₀`, `e₁`):
`⟪ψ 0, ψ t⟫ = e^{-i (E₀ + E₁) t / (2ħ)} cos ((E₁ - E₀) t / (2ħ))` (Lean division; at `ħ = 0` both
sides are `1`). -/
theorem twoLevel_overlap (ho : Orthonormal ℂ ![e₀, e₁]) (t : ℝ) :
    ⟪twoLevelψ e₀ e₁ E₀ E₁ ħ 0, twoLevelψ e₀ e₁ E₀ E₁ ħ t⟫_ℂ =
      phase ((E₀ + E₁) / 2) ħ t * (Real.cos ((E₁ - E₀) * t / (2 * ħ)) : ℂ) := by
  rw [twoLevel_inner ho, phase_zero, phase_zero, map_one, one_mul, one_mul]
  have h2 := Complex.two_cos (((E₁ - E₀) * t / (2 * ħ) : ℝ) : ℂ)
  rw [Complex.ofReal_cos]
  have hp0 : phase E₀ ħ t = phase ((E₀ + E₁) / 2) ħ t *
      Complex.exp ((((E₁ - E₀) * t / (2 * ħ) : ℝ) : ℂ) * I) := by
    unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hp1 : phase E₁ ħ t = phase ((E₀ + E₁) / 2) ħ t *
      Complex.exp (-(((E₁ - E₀) * t / (2 * ħ) : ℝ) : ℂ) * I) := by
    unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hp0, hp1]
  linear_combination (phase ((E₀ + E₁) / 2) ħ t / 2) * h2.symm

/-- Size of the survival amplitude: `‖⟪ψ 0, ψ t⟫‖ = |cos ((E₁ - E₀) t / (2ħ))|`. -/
theorem twoLevel_norm_overlap (ho : Orthonormal ℂ ![e₀, e₁]) (t : ℝ) :
    ‖⟪twoLevelψ e₀ e₁ E₀ E₁ ħ 0, twoLevelψ e₀ e₁ E₀ E₁ ħ t⟫_ℂ‖ =
      |Real.cos ((E₁ - E₀) * t / (2 * ħ))| := by
  rw [twoLevel_overlap ho, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Exact saturation for all admissible times: for `0 < ħ`, orthonormal `e₀`, `e₁`, and every `t`
with `ΔE |t| / ħ ≤ π / 2` (here `ΔE = |E₁ - E₀| / 2`), the size of the survival amplitude of the
balanced superposition equals `cos (ΔE |t| / ħ)`, `‖⟪ψ 0, ψ t⟫‖ = cos (ΔE |t| / ħ)`: the
Mandelstam-Tamm bound holds with equality. -/
theorem twoLevel_saturates (ho : Orthonormal ℂ ![e₀, e₁]) (hħ : 0 < ħ) (t : ℝ)
    (ht : energySpread (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0 * |t| / ħ ≤ π / 2) :
    ‖⟪twoLevelψ e₀ e₁ E₀ E₁ ħ 0, twoLevelψ e₀ e₁ E₀ E₁ ħ t⟫_ℂ‖ =
      Real.cos (energySpread (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0 * |t| / ħ) := by
  rw [twoLevel_energySpread ho] at ht ⊢
  rw [twoLevel_norm_overlap ho]
  have hx : |E₁ - E₀| / 2 * |t| / ħ = |(E₁ - E₀) * t / (2 * ħ)| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hħ, abs_two]; ring
  rw [hx, Real.cos_abs] at ⊢
  rw [hx] at ht
  rw [abs_of_nonneg]
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · linarith [abs_nonneg ((E₁ - E₀) * t / (2 * ħ)), neg_abs_le ((E₁ - E₀) * t / (2 * ħ)), pi_pos]
  · linarith [le_abs_self ((E₁ - E₀) * t / (2 * ħ))]

/-- The orthogonalization time `π ħ / (2 ΔE)` is attained and is the least positive
orthogonalization time (`0 < ħ`, orthonormal `e₀`, `e₁`, `E₀ ≠ E₁`). -/
theorem twoLevel_isLeast (ho : Orthonormal ℂ ![e₀, e₁]) (hħ : 0 < ħ) (hE : E₀ ≠ E₁) :
    IsLeast {T : ℝ | 0 < T ∧
      ⟪twoLevelψ e₀ e₁ E₀ E₁ ħ 0, twoLevelψ e₀ e₁ E₀ E₁ ħ T⟫_ℂ = 0}
      (π * ħ / (2 * energySpread (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0)) := by
  have hΔ := twoLevel_energySpread (E₀ := E₀) (E₁ := E₁) (ħ := ħ) ho
  have hpos : 0 < |E₁ - E₀| / 2 := by
    have : 0 < |E₁ - E₀| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hE))
    linarith
  constructor
  · refine ⟨by rw [hΔ]; positivity, ?_⟩
    rw [← norm_eq_zero, twoLevel_norm_overlap ho, abs_eq_zero]
    have hne : |E₁ - E₀| ≠ 0 := by linarith
    have hx : (E₁ - E₀) * (π * ħ / (2 * energySpread (twoLevelH e₀ e₁ E₀ E₁)
        (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0)) / (2 * ħ) = π / 2 * ((E₁ - E₀) / |E₁ - E₀|) := by
      rw [hΔ]; field_simp
    rw [hx, ← Real.cos_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2), abs_div,
      abs_abs, div_self hne, mul_one, Real.cos_pi_div_two]
  · rintro T ⟨hT, hT0⟩
    have := (mt_orthogonal_time (twoLevel_solves ho hħ.ne')
      (orbitSymmetric_of_isSymmetric _ (twoLevelH_isSymmetric e₀ e₁ E₀ E₁) _) hħ
      (twoLevel_norm ho) hT0).2
    rwa [abs_of_pos hT] at this

end WitnessResults

/-- `ℂ²` has an orthonormal pair (its standard basis vectors), so the saturation example exists. -/
theorem orthonormal_pair_C2 :
    Orthonormal ℂ ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1] := by
  have : ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1] =
      fun i => EuclideanSpace.single i (1 : ℂ) := by
    funext i; fin_cases i <;> rfl
  rw [this]
  exact EuclideanSpace.orthonormal_single

universe u

/-- Q-0102 flagship: the Mandelstam-Tamm bound in every complex inner product space.

Part 1 (any complex inner product space `H`, any map `Hop : H → H`, any `ħ > 0`, any solution
`ψ : ℝ → H` of `i ħ ψ' = Hop ψ` (`SolvesSchrodinger`) along which `Hop` is symmetric
(`OrbitSymmetric`), `‖ψ 0‖ = 1`; `ΔE = energySpread Hop ψ 0`):
norm, mean energy and energy spread are conserved; the differential bound
`|d/dt ‖⟪ψ 0, ψ t⟫‖²| ≤ (2 ΔE/ħ) ‖⟪ψ 0, ψ t⟫‖ √(1 - ‖⟪ψ 0, ψ t⟫‖²)`; the survival bound
`cos (ΔE |t|/ħ) ≤ ‖⟪ψ 0, ψ t⟫‖` when `ΔE |t|/ħ ≤ π/2`; the angle bound
`arccos ‖⟪ψ 0, ψ t⟫‖ ≤ ΔE |t|/ħ` for all `t`; orthogonality at `T` forces `ΔE > 0` and
`π ħ/(2 ΔE) ≤ |T|`; for every continuous linear `A` with `⟪A x, y⟫ = ⟪x, A y⟫`, the expectation
`re ⟪ψ t, A (ψ t)⟫` has derivative `d = -(2/ħ) im ⟪Hop (ψ t), A (ψ t)⟫` with
`|d| ≤ (2/ħ) ΔE ΔA(t)` and, for any derivative `d ≠ 0`, `ħ/2 ≤ ΔE (ΔA(t)/|d|)`.
Part 2: symmetric linear maps (bounded or not) and symmetric operators on a domain containing the
orbit satisfy the orbit-symmetry hypothesis.
Part 3 (saturation, any `H` with orthonormal `e₀`, `e₁`, energies `E₀ ≠ E₁`, `ħ > 0`): `twoLevelH`
is symmetric, the balanced superposition solves `i ħ ψ' = twoLevelH ψ` with `‖ψ 0‖ = 1` and
`ΔE = |E₁ - E₀|/2`, attains `‖⟪ψ 0, ψ t⟫‖ = cos (ΔE |t|/ħ)` whenever `ΔE |t|/ħ ≤ π/2`, and
`π ħ/(2 ΔE)` is the least positive orthogonalization time; `ℂ²` has such a pair. -/
theorem Q0102_mandelstam_tamm_energy_time_complete :
    (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Hop : H → H) (ħ : ℝ)
        (ψ : ℝ → H), SolvesSchrodinger Hop ħ ψ → OrbitSymmetric Hop ψ → 0 < ħ → ‖ψ 0‖ = 1 →
      (∀ t, ‖ψ t‖ = 1 ∧ meanEnergy Hop ψ t = meanEnergy Hop ψ 0 ∧
        energySpread Hop ψ t = energySpread Hop ψ 0) ∧
      (∀ t, ∃ d, HasDerivAt (fun s => ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2) d t ∧
        |d| ≤ 2 * energySpread Hop ψ 0 / ħ * ‖⟪ψ 0, ψ t⟫_ℂ‖ * √(1 - ‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2)) ∧
      (∀ t, energySpread Hop ψ 0 * |t| / ħ ≤ π / 2 →
        Real.cos (energySpread Hop ψ 0 * |t| / ħ) ≤ ‖⟪ψ 0, ψ t⟫_ℂ‖) ∧
      (∀ t, Real.arccos ‖⟪ψ 0, ψ t⟫_ℂ‖ ≤ energySpread Hop ψ 0 * |t| / ħ) ∧
      (∀ T, ⟪ψ 0, ψ T⟫_ℂ = 0 →
        0 < energySpread Hop ψ 0 ∧ π * ħ / (2 * energySpread Hop ψ 0) ≤ |T|) ∧
      (∀ A : H →L[ℂ] H, (∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) → ∀ t,
        (HasDerivAt (fun s => (⟪ψ s, A (ψ s)⟫_ℂ).re) (-(2 / ħ) * (⟪Hop (ψ t), A (ψ t)⟫_ℂ).im) t ∧
          |-(2 / ħ) * (⟪Hop (ψ t), A (ψ t)⟫_ℂ).im| ≤
            2 / ħ * energySpread Hop ψ 0 * obsSpread A ψ t) ∧
        ∀ d, HasDerivAt (fun s => (⟪ψ s, A (ψ s)⟫_ℂ).re) d t → d ≠ 0 →
          ħ / 2 ≤ energySpread Hop ψ 0 * (obsSpread A ψ t / |d|))) ∧
    (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : ℝ → H),
      (∀ T : H →ₗ[ℂ] H, T.IsSymmetric → OrbitSymmetric T ψ) ∧
      (∀ (D : Submodule ℂ H) (T : D →ₗ[ℂ] H), (∀ x y : D, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ) →
        ∀ Hop : H → H, (∀ t, ψ t ∈ D) → (∀ x : D, Hop x = T x) → OrbitSymmetric Hop ψ)) ∧
    (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e₀ e₁ : H) (E₀ E₁ ħ : ℝ),
      Orthonormal ℂ ![e₀, e₁] → 0 < ħ → E₀ ≠ E₁ →
      (twoLevelH e₀ e₁ E₀ E₁).IsSymmetric ∧
      SolvesSchrodinger (twoLevelH e₀ e₁ E₀ E₁) ħ (twoLevelψ e₀ e₁ E₀ E₁ ħ) ∧
      ‖twoLevelψ e₀ e₁ E₀ E₁ ħ 0‖ = 1 ∧
      energySpread (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0 = |E₁ - E₀| / 2 ∧
      (∀ t, energySpread (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0 * |t| / ħ ≤ π / 2 →
        ‖⟪twoLevelψ e₀ e₁ E₀ E₁ ħ 0, twoLevelψ e₀ e₁ E₀ E₁ ħ t⟫_ℂ‖ =
          Real.cos (energySpread (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0 * |t| / ħ)) ∧
      IsLeast {T : ℝ | 0 < T ∧
        ⟪twoLevelψ e₀ e₁ E₀ E₁ ħ 0, twoLevelψ e₀ e₁ E₀ E₁ ħ T⟫_ℂ = 0}
        (π * ħ / (2 * energySpread (twoLevelH e₀ e₁ E₀ E₁) (twoLevelψ e₀ e₁ E₀ E₁ ħ) 0))) ∧
    Orthonormal ℂ ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1] := by
  refine ⟨?_, ?_, ?_, orthonormal_pair_C2⟩
  · intro H _ _ Hop ħ ψ hψ hS hħ h0
    refine ⟨fun t => ⟨by rw [norm_conserved hψ hS t, h0], meanEnergy_conserved hψ hS hħ.ne' t,
      energySpread_conserved hψ hS hħ.ne' t⟩, fun t => mt_differential hψ hS hħ h0 t,
      fun t ht => mt_survival hψ hS hħ h0 t ht, fun t => mt_angle hψ hS hħ h0 t,
      fun T hT => mt_orthogonal_time hψ hS hħ h0 hT, fun A hA t => ⟨observable_rate hψ hS hħ h0 A hA t,
      fun d hd hd0 => mt_observable_time hψ hS hħ h0 A hA t d hd hd0⟩⟩
  · intro H _ _ ψ
    exact ⟨fun T hT => orbitSymmetric_of_isSymmetric T hT ψ,
      fun D T hT Hop hD hHop => orbitSymmetric_of_domain D T hT Hop ψ hD hHop⟩
  · intro H _ _ e₀ e₁ E₀ E₁ ħ ho hħ hE
    exact ⟨twoLevelH_isSymmetric e₀ e₁ E₀ E₁, twoLevel_solves ho hħ.ne', twoLevel_norm ho,
      twoLevel_energySpread ho, fun t ht => twoLevel_saturates ho hħ t ht, twoLevel_isLeast ho hħ hE⟩

end W23Q0102

/-!
# Q-0070: stationary scattering by a rectangular potential barrier

A particle of mass `m > 0` and energy `E > 0` meets the barrier `V x = V₀` for `0 < x < L` and
`V x = 0` otherwise (`V₀ > 0`, `L > 0`, `ħ > 0`). We define scattering solutions of the stationary
Schroedinger equation, prove existence and uniqueness, compute the reflection and transmission
amplitudes in closed form, prove flux conservation, and study the three energy regimes.
-/

namespace W23Q0070

noncomputable section

/-! ## The fundamental pair of `y'' = lam * y` -/

/-- Even fundamental solution of `y'' = lam * y`: `cosh (√lam * x)` for `lam > 0`, `1` for
`lam = 0`, `cos (√(-lam) * x)` for `lam < 0`. -/
def cS (lam x : ℝ) : ℝ :=
  if 0 < lam then Real.cosh (Real.sqrt lam * x)
  else if lam = 0 then 1 else Real.cos (Real.sqrt (-lam) * x)

/-- Odd fundamental solution of `y'' = lam * y`: `sinh (√lam * x) / √lam` for `lam > 0`, `x` for
`lam = 0`, `sin (√(-lam) * x) / √(-lam)` for `lam < 0`. -/
def sS (lam x : ℝ) : ℝ :=
  if 0 < lam then Real.sinh (Real.sqrt lam * x) / Real.sqrt lam
  else if lam = 0 then x else Real.sin (Real.sqrt (-lam) * x) / Real.sqrt (-lam)

/-- The derivative of `cS lam` at `x` is `lam * sS lam x`. -/
theorem hasDerivAt_cS (lam x : ℝ) : HasDerivAt (cS lam) (lam * sS lam x) x := by
  rcases lt_trichotomy lam 0 with h | h | h
  · have hs : 0 < Real.sqrt (-lam) := Real.sqrt_pos.2 (by linarith)
    have hsq : Real.sqrt (-lam) ^ 2 = -lam := Real.sq_sqrt (by linarith)
    have e : cS lam = fun y => Real.cos (Real.sqrt (-lam) * y) := by
      funext y; simp [cS, h.not_gt, h.ne]
    rw [e]
    have := ((hasDerivAt_id x).const_mul (Real.sqrt (-lam))).cos
    convert this using 1
    simp only [sS, h.not_gt, h.ne, if_false, id]
    field_simp
    linear_combination (Real.sin (Real.sqrt (-lam) * x)) * hsq
  · subst h
    have e : cS 0 = fun _ => (1 : ℝ) := by funext y; simp [cS]
    rw [e]; simpa using hasDerivAt_const x (1 : ℝ)
  · have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 h
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt h.le
    have e : cS lam = fun y => Real.cosh (Real.sqrt lam * y) := by
      funext y; simp [cS, h]
    rw [e]
    have := ((hasDerivAt_id x).const_mul (Real.sqrt lam)).cosh
    convert this using 1
    simp only [sS, h, if_true, id]
    field_simp
    linear_combination (-Real.sinh (Real.sqrt lam * x)) * hsq

/-- The derivative of `sS lam` at `x` is `cS lam x`. -/
theorem hasDerivAt_sS (lam x : ℝ) : HasDerivAt (sS lam) (cS lam x) x := by
  rcases lt_trichotomy lam 0 with h | h | h
  · have hs : 0 < Real.sqrt (-lam) := Real.sqrt_pos.2 (by linarith)
    have e : sS lam = fun y => Real.sin (Real.sqrt (-lam) * y) / Real.sqrt (-lam) := by
      funext y; simp [sS, h.not_gt, h.ne]
    rw [e]
    have := (((hasDerivAt_id x).const_mul (Real.sqrt (-lam))).sin).div_const (Real.sqrt (-lam))
    convert this using 1
    simp only [cS, h.not_gt, h.ne, if_false, id]
    field_simp
  · subst h
    have e : sS 0 = fun y => y := by funext y; simp [sS]
    rw [e]; simpa [cS] using hasDerivAt_id x
  · have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 h
    have e : sS lam = fun y => Real.sinh (Real.sqrt lam * y) / Real.sqrt lam := by
      funext y; simp [sS, h]
    rw [e]
    have := (((hasDerivAt_id x).const_mul (Real.sqrt lam)).sinh).div_const (Real.sqrt lam)
    convert this using 1
    simp only [cS, h, if_true, id]
    field_simp

/-- `cS lam 0 = 1`. -/
theorem cS_zero (lam : ℝ) : cS lam 0 = 1 := by
  unfold cS; split_ifs <;> simp

/-- `sS lam 0 = 0`. -/
theorem sS_zero (lam : ℝ) : sS lam 0 = 0 := by
  unfold sS; split_ifs <;> simp

/-- The Wronskian identity `cS lam x ^ 2 - lam * sS lam x ^ 2 = 1`. -/
theorem cS_sq_sub (lam x : ℝ) : cS lam x ^ 2 - lam * sS lam x ^ 2 = 1 := by
  rcases lt_trichotomy lam 0 with h | h | h
  · have hs : 0 < Real.sqrt (-lam) := Real.sqrt_pos.2 (by linarith)
    have hsq : Real.sqrt (-lam) ^ 2 = -lam := Real.sq_sqrt (by linarith)
    simp only [cS, sS, h.not_gt, h.ne, if_false]
    field_simp
    linear_combination (-(Real.sin (Real.sqrt (-lam) * x)) ^ 2) * hsq
      + (Real.sqrt (-lam)) ^ 2 * Real.cos_sq_add_sin_sq (Real.sqrt (-lam) * x)
  · subst h; simp [cS]
  · have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 h
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt h.le
    simp only [cS, sS, h, if_true]
    field_simp
    linear_combination ((Real.sinh (Real.sqrt lam * x)) ^ 2) * hsq
      + (Real.sqrt lam) ^ 2 * Real.cosh_sq_sub_sinh_sq (Real.sqrt lam * x)

/-- `cS lam` is continuous. -/
theorem continuous_cS (lam : ℝ) : Continuous (cS lam) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_cS lam x).continuousAt

/-- `sS lam` is continuous. -/
theorem continuous_sS (lam : ℝ) : Continuous (sS lam) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_sS lam x).continuousAt

/-! ## Constancy and the Wronskian transfer relation -/

/-- A function `ℝ → ℂ` with derivative `0` at every point of an open preconnected set `U` takes
the same value at any two points of `U`. -/
theorem const_of_hasDerivAt_zero {f : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hf : ∀ x ∈ U, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ U)
    (hy : y ∈ U) : f x = f y :=
  hU.is_const_of_deriv_eq_zero hU'
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf z hz).deriv) hx hy

/-- Wronskian constancy. Let `U` be open and preconnected, `ψ : ℝ → ℂ` differentiable, and
`deriv ψ` have derivative `lam * ψ x` at every `x ∈ U`. Then `ψ * cS lam - ψ' * sS lam` and
`ψ' * cS lam - lam * ψ * sS lam` take equal values at any two points `x, y` of `U`, where `ψ'` is
`deriv ψ`. -/
theorem wronskian_const {ψ : ℝ → ℂ} {lam : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hψ : Differentiable ℝ ψ)
    (h2 : ∀ x ∈ U, HasDerivAt (deriv ψ) ((lam : ℂ) * ψ x) x) {x y : ℝ} (hx : x ∈ U)
    (hy : y ∈ U) :
    ψ x * (cS lam x : ℂ) - deriv ψ x * (sS lam x : ℂ)
        = ψ y * (cS lam y : ℂ) - deriv ψ y * (sS lam y : ℂ) ∧
    deriv ψ x * (cS lam x : ℂ) - (lam : ℂ) * ψ x * (sS lam x : ℂ)
        = deriv ψ y * (cS lam y : ℂ) - (lam : ℂ) * ψ y * (sS lam y : ℂ) := by
  have hc : ∀ z, HasDerivAt (fun w : ℝ => (cS lam w : ℂ)) ((lam * sS lam z : ℝ) : ℂ) z :=
    fun z => (hasDerivAt_cS lam z).ofReal_comp
  have hs : ∀ z, HasDerivAt (fun w : ℝ => (sS lam w : ℂ)) ((cS lam z : ℝ) : ℂ) z :=
    fun z => (hasDerivAt_sS lam z).ofReal_comp
  constructor
  · refine const_of_hasDerivAt_zero
      (f := fun w => ψ w * (cS lam w : ℂ) - deriv ψ w * (sS lam w : ℂ))
      hU hU' (fun z hz => ?_) hx hy
    have := ((hψ z).hasDerivAt.mul (hc z)).sub ((h2 z hz).mul (hs z))
    convert this using 1
    push_cast; ring
  · refine const_of_hasDerivAt_zero
      (f := fun w => deriv ψ w * (cS lam w : ℂ) - (lam : ℂ) * ψ w * (sS lam w : ℂ))
      hU hU' (fun z hz => ?_) hx hy
    have := ((h2 z hz).mul (hc z)).sub ((((hψ z).hasDerivAt).const_mul (lam : ℂ)).mul (hs z))
    convert this using 1
    push_cast; ring

/-- Transfer relation on `[0, L]`. Let `0 < L`, `ψ : ℝ → ℂ` differentiable with `deriv ψ`
continuous, and `deriv ψ` have derivative `lam * ψ x` at every `x` with `0 < x < L`. Then for every
`x` with `0 ≤ x ≤ L`: `ψ x = cS lam x * ψ 0 + sS lam x * ψ' 0` and
`ψ' x = lam * sS lam x * ψ 0 + cS lam x * ψ' 0`, where `ψ'` is `deriv ψ`. -/
theorem transfer {ψ : ℝ → ℂ} {lam L : ℝ} (hL : 0 < L) (hψ : Differentiable ℝ ψ)
    (hψ' : Continuous (deriv ψ))
    (h2 : ∀ x, 0 < x → x < L → HasDerivAt (deriv ψ) ((lam : ℂ) * ψ x) x) {x : ℝ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    ψ x = (cS lam x : ℂ) * ψ 0 + (sS lam x : ℂ) * deriv ψ 0 ∧
    deriv ψ x = (lam : ℂ) * (sS lam x : ℂ) * ψ 0 + (cS lam x : ℂ) * deriv ψ 0 := by
  have hcc : Continuous fun w : ℝ => (cS lam w : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_cS lam)
  have hsc : Continuous fun w : ℝ => (sS lam w : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_sS lam)
  have hmid : L / 2 ∈ Set.Ioo (0 : ℝ) L := ⟨by linarith, by linarith⟩
  have hW := fun z (hz : z ∈ Set.Ioo (0 : ℝ) L) =>
    wronskian_const (lam := lam) isOpen_Ioo isPreconnected_Ioo hψ
      (fun w hw => h2 w hw.1 hw.2) hz hmid
  have hcl : x ∈ closure (Set.Ioo (0 : ℝ) L) := by
    rw [closure_Ioo hL.ne]; exact ⟨hx0, hxL⟩
  have h0cl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) L) := by
    rw [closure_Ioo hL.ne]; exact ⟨le_rfl, hL.le⟩
  have eF : Set.EqOn (fun w => ψ w * (cS lam w : ℂ) - deriv ψ w * (sS lam w : ℂ))
      (fun _ => ψ (L / 2) * (cS lam (L / 2) : ℂ) - deriv ψ (L / 2) * (sS lam (L / 2) : ℂ))
      (closure (Set.Ioo 0 L)) :=
    Set.EqOn.closure (fun z hz => (hW z hz).1)
      ((hψ.continuous.mul hcc).sub (hψ'.mul hsc)) continuous_const
  have eG : Set.EqOn (fun w => deriv ψ w * (cS lam w : ℂ) - (lam : ℂ) * ψ w * (sS lam w : ℂ))
      (fun _ => deriv ψ (L / 2) * (cS lam (L / 2) : ℂ)
        - (lam : ℂ) * ψ (L / 2) * (sS lam (L / 2) : ℂ))
      (closure (Set.Ioo 0 L)) :=
    Set.EqOn.closure (fun z hz => (hW z hz).2)
      ((hψ'.mul hcc).sub ((continuous_const.mul hψ.continuous).mul hsc)) continuous_const
  have hF := (eF hcl).trans (eF h0cl).symm
  have hG := (eG hcl).trans (eG h0cl).symm
  simp only [cS_zero, sS_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    sub_zero] at hF hG
  have hWr : ((cS lam x : ℝ) : ℂ) ^ 2 - (lam : ℂ) * ((sS lam x : ℝ) : ℂ) ^ 2 = 1 := by
    have := cS_sq_sub lam x
    exact_mod_cast this
  constructor
  · linear_combination (cS lam x : ℂ) * hF + (sS lam x : ℂ) * hG - ψ x * hWr
  · linear_combination (lam : ℂ) * (sS lam x : ℂ) * hF + (cS lam x : ℂ) * hG - deriv ψ x * hWr

/-! ## Gluing two pieces -/

/-- Two-piece gluing at `a`: the value is `f x` for `x ≤ a` and `g x` for `x > a`. -/
def piece2 (a : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ := if x ≤ a then f x else g x

/-- If `f`, `g : ℝ → ℂ` are continuous and `f a = g a`, then `piece2 a f g` is continuous. -/
theorem continuous_piece2 {a : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f a = g a) : Continuous (piece2 a f g) := by
  unfold piece2
  exact Continuous.if_le hf hg continuous_id continuous_const
    (fun x hx => by rw [hx, hfg])

/-- Away from the gluing point `a`: if `x ≠ a`, `HasDerivAt f u x` and `HasDerivAt g v x`, then
`piece2 a f g` has derivative `u` (when `x ≤ a`) or `v` (otherwise) at `x`. -/
theorem hasDerivAt_piece2_off {a x : ℝ} {f g : ℝ → ℂ} {u v : ℂ} (hf : HasDerivAt f u x)
    (hg : HasDerivAt g v x) (hx : x ≠ a) :
    HasDerivAt (piece2 a f g) (if x ≤ a then u else v) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have e : piece2 a f g =ᶠ[nhds x] f := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [piece2, (Set.mem_Iio.mp hy).le]
    rw [if_pos h.le]
    exact hf.congr_of_eventuallyEq e
  · have e : piece2 a f g =ᶠ[nhds x] g := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [piece2, not_le.mpr (Set.mem_Ioi.mp hy)]
    rw [if_neg (not_le.mpr h)]
    exact hg.congr_of_eventuallyEq e

/-- At the gluing point: if `HasDerivAt f u a`, `HasDerivAt g u a` and `f a = g a`, then
`piece2 a f g` has derivative `u` at `a`. -/
theorem hasDerivAt_piece2_at {a : ℝ} {f g : ℝ → ℂ} {u : ℂ} (hf : HasDerivAt f u a)
    (hg : HasDerivAt g u a) (hfg : f a = g a) : HasDerivAt (piece2 a f g) u a := by
  have h1 : HasDerivWithinAt (piece2 a f g) u (Set.Iic a) a :=
    hf.hasDerivWithinAt.congr (fun y hy => by simp [piece2, Set.mem_Iic.mp hy])
      (by simp [piece2])
  have h2 : HasDerivWithinAt (piece2 a f g) u (Set.Ici a) a := by
    refine hg.hasDerivWithinAt.congr (fun y hy => ?_) (by simp [piece2, hfg])
    by_cases hya : y ≤ a
    · have : y = a := le_antisymm hya hy
      subst this; simp [piece2, hfg]
    · simp [piece2, hya]
  have := h1.union h2
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  exact this

/-- Global gluing. If `f` has derivative `f' x` and `g` has derivative `g' x` at every `x`,
`f a = g a` and `f' a = g' a`, then `piece2 a f g` has derivative `piece2 a f' g' x` at every
`x`. -/
theorem hasDerivAt_piece2 {a : ℝ} {f g f' g' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f a = g a) (h1 : f' a = g' a) (x : ℝ) :
    HasDerivAt (piece2 a f g) (piece2 a f' g' x) x := by
  by_cases hx : x = a
  · subst hx
    have : piece2 x f' g' x = f' x := by simp [piece2]
    rw [this]
    exact hasDerivAt_piece2_at (hf x) (h1 ▸ hg x) h0
  · exact hasDerivAt_piece2_off (hf x) (hg x) hx

/-! ## Exponential and fundamental-pair families -/

/-- `pw A B κ x = A * exp (κ x) + B * exp (-(κ x))`. -/
def pw (A B κ : ℂ) (x : ℝ) : ℂ := A * Complex.exp (κ * x) + B * Complex.exp (-(κ * x))

/-- The derivative of `pw A B κ` is `pw (κ * A) (-(κ * B)) κ`. -/
theorem hasDerivAt_pw (A B κ : ℂ) (x : ℝ) :
    HasDerivAt (pw A B κ) (pw (κ * A) (-(κ * B)) κ x) x := by
  have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have e1 := ((hid.const_mul κ).cexp).const_mul A
  have e2 := ((hid.const_mul κ).neg.cexp).const_mul B
  have := e1.add e2
  convert this using 1
  simp only [pw, Pi.neg_apply]; ring

/-- `pw A B κ` is continuous. -/
theorem continuous_pw (A B κ : ℂ) : Continuous (pw A B κ) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_pw A B κ x).continuousAt

/-- `fp A B lam x = A * cS lam x + B * sS lam x`. -/
def fp (A B : ℂ) (lam : ℝ) (x : ℝ) : ℂ := A * (cS lam x : ℂ) + B * (sS lam x : ℂ)

/-- The derivative of `fp A B lam` is `fp B (lam * A) lam`. -/
theorem hasDerivAt_fp (A B : ℂ) (lam x : ℝ) :
    HasDerivAt (fp A B lam) (fp B ((lam : ℂ) * A) lam x) x := by
  have e1 := (hasDerivAt_cS lam x).ofReal_comp.const_mul A
  have e2 := (hasDerivAt_sS lam x).ofReal_comp.const_mul B
  have := e1.add e2
  convert this using 1
  simp only [fp]; push_cast; ring

/-- `fp A B lam` is continuous. -/
theorem continuous_fp (A B : ℂ) (lam : ℝ) : Continuous (fp A B lam) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_fp A B lam x).continuousAt

/-! ## Algebra of the matching conditions -/

/-- For real `k, lam, C, S` with `C ^ 2 - lam * S ^ 2 = 1`, the complex number
`D = 2 i k C + (k ^ 2 - lam) S` has `normSq D = 4 k ^ 2 + (k ^ 2 + lam) ^ 2 S ^ 2`. -/
theorem normSq_D (k lam C S : ℝ) (hW : C ^ 2 - lam * S ^ 2 = 1) :
    Complex.normSq (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S)
      = 4 * k ^ 2 + (k ^ 2 + lam) ^ 2 * S ^ 2 := by
  have e : (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S)
      = (((k ^ 2 - lam) * S : ℝ) : ℂ) + ((2 * k * C : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.normSq_add_mul_I]
  linear_combination 4 * k ^ 2 * hW

/-- For real `k, lam, C, S` with `0 < k` and `C ^ 2 - lam * S ^ 2 = 1`, the denominator
`D = 2 i k C + (k ^ 2 - lam) S` is nonzero. -/
theorem D_ne_zero (k lam C S : ℝ) (hk : 0 < k) (hW : C ^ 2 - lam * S ^ 2 = 1) :
    (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S) ≠ 0 := by
  intro h
  have := normSq_D k lam C S hW
  rw [h, map_zero] at this
  nlinarith [sq_nonneg ((k ^ 2 + lam) * S), sq_nonneg k, mul_pos hk hk]

/-- Solving the matching conditions. Let `k, lam, C, S` be real with `0 < k` and
`C ^ 2 - lam * S ^ 2 = 1`, and let `r τ : ℂ` satisfy `τ = C (1 + r) + S (i k (1 - r))` and
`i k τ = lam S (1 + r) + C (i k (1 - r))`. Then `r = (k ^ 2 + lam) S / D` and `τ = 2 i k / D` with
`D = 2 i k C + (k ^ 2 - lam) S`. -/
theorem solve_match (k lam C S : ℝ) (hk : 0 < k) (hW : C ^ 2 - lam * S ^ 2 = 1) {r τ : ℂ}
    (h1 : τ = C * (1 + r) + S * (Complex.I * k * (1 - r)))
    (h2 : Complex.I * k * τ = lam * S * (1 + r) + C * (Complex.I * k * (1 - r))) :
    r = ((k : ℂ) ^ 2 + lam) * S / (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S) ∧
    τ = 2 * Complex.I * k / (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S) := by
  have hD := D_ne_zero k lam C S hk hW
  have hWc : (C : ℂ) ^ 2 - (lam : ℂ) * (S : ℂ) ^ 2 = 1 := by exact_mod_cast hW
  have hr : r * (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S) = ((k : ℂ) ^ 2 + lam) * S := by
    linear_combination h2 - (Complex.I * k) * h1 + ((k : ℂ) ^ 2 * S * (r - 1)) * Complex.I_sq
  refine ⟨eq_div_of_mul_eq hD hr, eq_div_of_mul_eq hD ?_⟩
  linear_combination (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S) * h1
    + ((C : ℂ) - Complex.I * k * S) * hr + 2 * Complex.I * k * hWc
    + 2 * (k : ℂ) ^ 2 * C * S * Complex.I_sq

/-- Converse of `solve_match`. Let `k, lam, C, S` be real with `0 < k` and
`C ^ 2 - lam * S ^ 2 = 1`, `D = 2 i k C + (k ^ 2 - lam) S`, `r = (k ^ 2 + lam) S / D` and
`τ = 2 i k / D`. Then `τ = C (1 + r) + S (i k (1 - r))` and
`i k τ = lam S (1 + r) + C (i k (1 - r))`. -/
theorem solves_matching (k lam C S : ℝ) (hk : 0 < k) (hW : C ^ 2 - lam * S ^ 2 = 1) {r τ : ℂ}
    (hr : r = ((k : ℂ) ^ 2 + lam) * S / (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S))
    (hτ : τ = 2 * Complex.I * k / (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S)) :
    τ = C * (1 + r) + S * (Complex.I * k * (1 - r)) ∧
    Complex.I * k * τ = lam * S * (1 + r) + C * (Complex.I * k * (1 - r)) := by
  have hD := D_ne_zero k lam C S hk hW
  have hWc : (C : ℂ) ^ 2 - (lam : ℂ) * (S : ℂ) ^ 2 = 1 := by exact_mod_cast hW
  have hτD : τ * (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S) = 2 * Complex.I * k := by
    rw [hτ]; exact div_mul_cancel₀ _ hD
  have hrD : r * (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S) = ((k : ℂ) ^ 2 + lam) * S := by
    rw [hr]; exact div_mul_cancel₀ _ hD
  constructor
  · apply mul_right_cancel₀ hD
    linear_combination hτD + ((S : ℂ) * Complex.I * k - C) * hrD - 2 * Complex.I * k * hWc
      - 2 * (k : ℂ) ^ 2 * S * C * Complex.I_sq
  · apply mul_right_cancel₀ hD
    linear_combination (Complex.I * k) * hτD + ((C : ℂ) * Complex.I * k - lam * S) * hrD
      + 2 * (k : ℂ) ^ 2 * hWc + 2 * (k : ℂ) ^ 2 * (1 - (C : ℂ) ^ 2) * Complex.I_sq

/-- Transmission probability. For real `k, lam, C, S` with `0 < k` and
`C ^ 2 - lam * S ^ 2 = 1`: `‖2 i k / D‖ ^ 2 = 4 k ^ 2 / (4 k ^ 2 + (k ^ 2 + lam) ^ 2 S ^ 2)`. -/
theorem norm_tau_sq (k lam C S : ℝ) (hk : 0 < k) (hW : C ^ 2 - lam * S ^ 2 = 1) :
    ‖2 * Complex.I * k / (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S)‖ ^ 2
      = 4 * k ^ 2 / (4 * k ^ 2 + (k ^ 2 + lam) ^ 2 * S ^ 2) := by
  rw [norm_div, div_pow, Complex.sq_norm (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S),
    normSq_D k lam C S hW]
  congr 1
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  norm_num; ring

/-- Reflection probability. For real `k, lam, C, S` with `C ^ 2 - lam * S ^ 2 = 1`:
`‖(k ^ 2 + lam) S / D‖ ^ 2 = (k ^ 2 + lam) ^ 2 S ^ 2 / (4 k ^ 2 + (k ^ 2 + lam) ^ 2 S ^ 2)`. -/
theorem norm_r_sq (k lam C S : ℝ) (hW : C ^ 2 - lam * S ^ 2 = 1) :
    ‖((k : ℂ) ^ 2 + lam) * S / (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S)‖ ^ 2
      = (k ^ 2 + lam) ^ 2 * S ^ 2 / (4 * k ^ 2 + (k ^ 2 + lam) ^ 2 * S ^ 2) := by
  rw [norm_div, div_pow, Complex.sq_norm (2 * Complex.I * k * C + ((k : ℂ) ^ 2 - lam) * S),
    normSq_D k lam C S hW]
  congr 1
  have : ((k : ℂ) ^ 2 + lam) * S = (((k ^ 2 + lam) * S : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-! ## The barrier problem -/

/-- Wave number outside the barrier, `kW m ħ E = √(2 m E) / ħ`. (`Real.sqrt` returns `0` on
negative input and division by `0` returns `0`; the results below assume `0 < m`, `0 < ħ`,
`0 < E`.) -/
def kW (m ħ E : ℝ) : ℝ := Real.sqrt (2 * m * E) / ħ

/-- `lamB m ħ V₀ E = 2 m (V₀ - E) / ħ ^ 2`; inside the barrier the stationary equation reads
`ψ'' = lamB m ħ V₀ E * ψ`. (Division by `0` returns `0`; the results below assume `0 < ħ`.) -/
def lamB (m ħ V₀ E : ℝ) : ℝ := 2 * m * (V₀ - E) / ħ ^ 2

/-- The rectangular barrier: `Vpot V₀ L x = V₀` if `0 < x < L`, and `0` otherwise. -/
def Vpot (V₀ L x : ℝ) : ℝ := if 0 < x ∧ x < L then V₀ else 0

/-- `IsScattering m ħ V₀ L E ψ r t`: `ψ : ℝ → ℂ` is a scattering solution with reflection amplitude
`r` and transmission amplitude `t`. Fields: `ψ` is differentiable on `ℝ` and `deriv ψ` is
continuous; at every `x ≠ 0`, `x ≠ L` the function `deriv ψ` has a derivative `a` with
`-(ħ ^ 2 / (2 m)) a + V x ψ x = E ψ x`; `ψ x = exp (i k x) + r exp (-(i k x))` for `x < 0`;
`ψ x = t exp (i k x)` for `L < x`, where `k = kW m ħ E` and `V = Vpot V₀ L` (division by `0` returns
`0`; the results assume `0 < m` and `0 < ħ`). -/
structure IsScattering (m ħ V₀ L E : ℝ) (ψ : ℝ → ℂ) (r t : ℂ) : Prop where
  diff : Differentiable ℝ ψ
  cont_deriv : Continuous (deriv ψ)
  schrodinger : ∀ x : ℝ, x ≠ 0 → x ≠ L → ∃ a : ℂ, HasDerivAt (deriv ψ) a x ∧
    -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * a + (Vpot V₀ L x : ℂ) * ψ x = (E : ℂ) * ψ x
  left : ∀ x : ℝ, x < 0 → ψ x = Complex.exp (Complex.I * kW m ħ E * x)
    + r * Complex.exp (-(Complex.I * kW m ħ E * x))
  right : ∀ x : ℝ, L < x → ψ x = t * Complex.exp (Complex.I * kW m ħ E * x)

/-- The denominator `D = 2 i k C + (k ^ 2 - lam) S`, with `k = kW m ħ E`, `lam = lamB m ħ V₀ E`,
`C = cS lam L`, `S = sS lam L`. -/
def Dden (m ħ V₀ L E : ℝ) : ℂ :=
  2 * Complex.I * (kW m ħ E : ℂ) * (cS (lamB m ħ V₀ E) L : ℂ)
    + ((kW m ħ E : ℂ) ^ 2 - (lamB m ħ V₀ E : ℂ)) * (sS (lamB m ħ V₀ E) L : ℂ)

/-- Closed-form reflection amplitude `rF = (k ^ 2 + lam) S / D` (division by `0` returns `0`;
`D_ne_zero` shows `D ≠ 0` when `0 < k`). -/
def rF (m ħ V₀ L E : ℝ) : ℂ :=
  ((kW m ħ E : ℂ) ^ 2 + (lamB m ħ V₀ E : ℂ)) * (sS (lamB m ħ V₀ E) L : ℂ) / Dden m ħ V₀ L E

/-- Closed-form value `tauF = 2 i k / D` of the transmitted wave at `x = L` (division by `0`
returns `0`; `D_ne_zero` shows `D ≠ 0` when `0 < k`). -/
def tauF (m ħ V₀ L E : ℝ) : ℂ := 2 * Complex.I * (kW m ħ E : ℂ) / Dden m ħ V₀ L E

/-- Closed-form transmission amplitude `tF = tauF * exp (-(i k L))`. -/
def tF (m ħ V₀ L E : ℝ) : ℂ :=
  tauF m ħ V₀ L E * Complex.exp (-(Complex.I * kW m ħ E * L))

/-- The explicit scattering solution: `exp (i k x) + rF exp (-(i k x))` for `x ≤ 0`;
`(1 + rF) cS lam x + i k (1 - rF) sS lam x` for `0 < x ≤ L`; `tF exp (i k x)` for `L < x`. -/
def psiF (m ħ V₀ L E : ℝ) : ℝ → ℂ :=
  piece2 0 (pw 1 (rF m ħ V₀ L E) (Complex.I * kW m ħ E))
    (piece2 L (fp (1 + rF m ħ V₀ L E) (Complex.I * kW m ħ E * (1 - rF m ħ V₀ L E))
      (lamB m ħ V₀ E)) (pw (tF m ħ V₀ L E) 0 (Complex.I * kW m ħ E)))

/-- Unified transmission probability
`Tprob m ħ V₀ L E = (1 + m V₀ ^ 2 (sS lam L) ^ 2 / (2 ħ ^ 2 E))⁻¹`, `lam = lamB m ħ V₀ E`
(division by `0` returns `0` and `0⁻¹ = 0`; the results below assume `0 < ħ` and `0 < E`). -/
def Tprob (m ħ V₀ L E : ℝ) : ℝ :=
  (1 + m * V₀ ^ 2 * sS (lamB m ħ V₀ E) L ^ 2 / (2 * ħ ^ 2 * E))⁻¹

/-- For `0 < m`, `0 < ħ`, `0 < E`: `0 < kW m ħ E`. -/
theorem kW_pos {m ħ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) : 0 < kW m ħ E :=
  div_pos (Real.sqrt_pos.2 (by positivity)) hħ

/-- For `0 < m`, `0 < ħ`, `0 < E`: `(ħ ^ 2 / (2 m)) * kW m ħ E ^ 2 = E`. -/
theorem kW_sq {m ħ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) :
    ħ ^ 2 / (2 * m) * kW m ħ E ^ 2 = E := by
  unfold kW
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- For `0 < m`, `0 < ħ`: `(ħ ^ 2 / (2 m)) * lamB m ħ V₀ E = V₀ - E`. -/
theorem lamB_mul {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) :
    ħ ^ 2 / (2 * m) * lamB m ħ V₀ E = V₀ - E := by
  unfold lamB
  field_simp

/-- If `ψ` and `g` agree on an open set `U`, `ψ` is differentiable with continuous derivative, `g`
has derivative `g' x` at every `x` and `g'` is continuous, then at every `x` in the closure of `U`:
`ψ x = g x` and `deriv ψ x = g' x`. -/
theorem eqOn_closure_deriv {ψ g g' : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hψ : Differentiable ℝ ψ) (hψ' : Continuous (deriv ψ)) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (h : Set.EqOn ψ g U) {x : ℝ} (hx : x ∈ closure U) :
    ψ x = g x ∧ deriv ψ x = g' x := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  refine ⟨h.closure hψ.continuous hgc hx, ?_⟩
  have h' : Set.EqOn (deriv ψ) g' U := by
    intro y hy
    have e : ψ =ᶠ[nhds y] g := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact h hz
    rw [e.deriv_eq]
    exact (hg y).deriv
  exact h'.closure hψ' hg' hx

/-! ## Uniqueness: every scattering solution has the closed form -/

/-- Inside the barrier. Let `0 < m`, `0 < ħ` and `IsScattering m ħ V₀ L E ψ r t`. Then for
`0 < x < L` the function `deriv ψ` has derivative `lamB m ħ V₀ E * ψ x` at `x`. -/
theorem IsScattering.inside {m ħ V₀ L E : ℝ} {ψ : ℝ → ℂ} {r t : ℂ} (hm : 0 < m) (hħ : 0 < ħ)
    (h : IsScattering m ħ V₀ L E ψ r t) {x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    HasDerivAt (deriv ψ) ((lamB m ħ V₀ E : ℂ) * ψ x) x := by
  obtain ⟨a, ha, hode⟩ := h.schrodinger x hx0.ne' hxL.ne
  have hV : Vpot V₀ L x = V₀ := by simp [Vpot, hx0, hxL]
  rw [hV] at hode
  have hc : ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) ≠ 0 := by
    have : ħ ^ 2 / (2 * m) ≠ 0 := by positivity
    exact_mod_cast this
  have hl : ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (lamB m ħ V₀ E : ℂ) = (V₀ : ℂ) - E := by
    have := lamB_mul (V₀ := V₀) (E := E) hm hħ
    exact_mod_cast this
  have : a = (lamB m ħ V₀ E : ℂ) * ψ x := by
    apply mul_left_cancel₀ hc
    linear_combination -hode - ψ x * hl
  rw [← this]; exact ha

/-- Boundary data at `0`. If `IsScattering m ħ V₀ L E ψ r t`, then `ψ 0 = 1 + r` and
`deriv ψ 0 = i k (1 - r)` with `k = kW m ħ E`. -/
theorem IsScattering.at_zero {m ħ V₀ L E : ℝ} {ψ : ℝ → ℂ} {r t : ℂ}
    (h : IsScattering m ħ V₀ L E ψ r t) :
    ψ 0 = 1 + r ∧ deriv ψ 0 = Complex.I * kW m ħ E * (1 - r) := by
  have hEq : Set.EqOn ψ (pw 1 r (Complex.I * kW m ħ E)) (Set.Iio 0) := by
    intro x hx
    rw [h.left x hx]; simp [pw]
  have := eqOn_closure_deriv isOpen_Iio h.diff h.cont_deriv (hasDerivAt_pw 1 r _)
    (continuous_pw _ _ _) hEq (x := 0) (by rw [closure_Iio]; exact Set.mem_Iic.2 le_rfl)
  obtain ⟨h1, h2⟩ := this
  refine ⟨by rw [h1]; simp [pw], by rw [h2]; simp [pw]; ring⟩

/-- Boundary data at `L`. If `IsScattering m ħ V₀ L E ψ r t`, then
`ψ L = t exp (i k L)` and `deriv ψ L = i k (t exp (i k L))` with `k = kW m ħ E`. -/
theorem IsScattering.at_L {m ħ V₀ L E : ℝ} {ψ : ℝ → ℂ} {r t : ℂ}
    (h : IsScattering m ħ V₀ L E ψ r t) :
    ψ L = t * Complex.exp (Complex.I * kW m ħ E * L) ∧
    deriv ψ L = Complex.I * kW m ħ E * (t * Complex.exp (Complex.I * kW m ħ E * L)) := by
  have hEq : Set.EqOn ψ (pw t 0 (Complex.I * kW m ħ E)) (Set.Ioi L) := by
    intro x hx
    rw [h.right x hx]; simp [pw]
  have := eqOn_closure_deriv isOpen_Ioi h.diff h.cont_deriv (hasDerivAt_pw t 0 _)
    (continuous_pw _ _ _) hEq (x := L) (by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl)
  obtain ⟨h1, h2⟩ := this
  refine ⟨by rw [h1]; simp [pw], by rw [h2]; simp [pw]; ring⟩

/-- Every scattering solution has the closed form. Let `0 < m`, `0 < ħ`, `0 < L`, `0 < E` and
`IsScattering m ħ V₀ L E ψ r t`. Then `r = rF m ħ V₀ L E`, `t = tF m ħ V₀ L E` and
`ψ = psiF m ħ V₀ L E`. -/
theorem IsScattering.closed_form {m ħ V₀ L E : ℝ} {ψ : ℝ → ℂ} {r t : ℂ} (hm : 0 < m)
    (hħ : 0 < ħ) (hL : 0 < L) (hE : 0 < E) (h : IsScattering m ħ V₀ L E ψ r t) :
    r = rF m ħ V₀ L E ∧ t = tF m ħ V₀ L E ∧ ψ = psiF m ħ V₀ L E := by
  have hk := kW_pos hm hħ hE
  obtain ⟨h0, h0'⟩ := h.at_zero
  obtain ⟨hLv, hL'⟩ := h.at_L
  have htr := fun x (hx0 : 0 ≤ x) (hxL : x ≤ L) =>
    transfer (lam := lamB m ħ V₀ E) hL h.diff h.cont_deriv
      (fun y hy0 hyL => h.inside hm hħ hy0 hyL) (x := x) hx0 hxL
  obtain ⟨t1, t2⟩ := htr L hL.le le_rfl
  rw [h0, h0', hLv] at t1
  rw [h0, h0', hL'] at t2
  have hW := cS_sq_sub (lamB m ħ V₀ E) L
  obtain ⟨hr, hτ⟩ := solve_match (kW m ħ E) (lamB m ħ V₀ E) (cS (lamB m ħ V₀ E) L)
    (sS (lamB m ħ V₀ E) L) hk hW (r := r)
    (τ := t * Complex.exp (Complex.I * kW m ħ E * L)) (by linear_combination t1)
    (by linear_combination t2)
  have hrF : r = rF m ħ V₀ L E := hr
  have htF : t = tF m ħ V₀ L E := by
    have e : t = t * Complex.exp (Complex.I * kW m ħ E * L)
        * Complex.exp (-(Complex.I * kW m ħ E * L)) := by
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [e, hτ]; rfl
  refine ⟨hrF, htF, ?_⟩
  funext x
  by_cases hx0 : x ≤ 0
  · simp only [psiF, piece2, if_pos hx0]
    rcases hx0.lt_or_eq with hx | hx
    · rw [h.left x hx, hrF]; simp [pw]
    · subst hx; rw [h0, hrF]; simp [pw]
  · push_neg at hx0
    by_cases hxL : x ≤ L
    · simp only [psiF, piece2, if_neg (not_le.2 hx0), if_pos hxL]
      rw [(htr x hx0.le hxL).1, h0, h0', hrF]
      simp only [fp]; ring
    · push_neg at hxL
      simp only [psiF, piece2, if_neg (not_le.2 hx0), if_neg (not_le.2 hxL)]
      rw [h.right x hxL, htF]; simp [pw]

/-! ## Existence -/

/-- `pw (κ (κ A)) (-(κ (-(κ B)))) κ x = κ ^ 2 * pw A B κ x`. -/
theorem pw_second (A B κ : ℂ) (x : ℝ) :
    pw (κ * (κ * A)) (-(κ * -(κ * B))) κ x = κ ^ 2 * pw A B κ x := by
  simp only [pw]; ring

/-- `fp (lam A) (lam B) lam x = lam * fp A B lam x`. -/
theorem fp_second (A B : ℂ) (lam x : ℝ) :
    fp ((lam : ℂ) * A) ((lam : ℂ) * B) lam x = (lam : ℂ) * fp A B lam x := by
  simp only [fp]; ring

/-- Gluing the three pieces. Let `κ : ℂ`, `lam L : ℝ` with `0 < L`, `r t : ℂ`, and assume the two
matching conditions `fp (1 + r) (κ (1 - r)) lam L = pw t 0 κ L` and
`fp (κ (1 - r)) (lam (1 + r)) lam L = pw (κ t) (-(κ 0)) κ L`. Then the glued function has, at
every `x`, the glued derivative. -/
theorem glue_three (κ : ℂ) (lam L : ℝ) (hL : 0 < L) (r t : ℂ)
    (hL1 : fp (1 + r) (κ * (1 - r)) lam L = pw t 0 κ L)
    (hL2 : fp (κ * (1 - r)) ((lam : ℂ) * (1 + r)) lam L = pw (κ * t) (-(κ * 0)) κ L)
    (x : ℝ) :
    HasDerivAt (piece2 0 (pw 1 r κ) (piece2 L (fp (1 + r) (κ * (1 - r)) lam) (pw t 0 κ)))
      (piece2 0 (pw (κ * 1) (-(κ * r)) κ)
        (piece2 L (fp (κ * (1 - r)) ((lam : ℂ) * (1 + r)) lam) (pw (κ * t) (-(κ * 0)) κ)) x)
      x := by
  have inner := hasDerivAt_piece2 (a := L) (hasDerivAt_fp (1 + r) (κ * (1 - r)) lam)
    (hasDerivAt_pw t 0 κ) hL1 hL2
  refine hasDerivAt_piece2 (hasDerivAt_pw 1 r κ) inner ?_ ?_ x
  · simp [piece2, hL.le, fp, pw, cS_zero, sS_zero]
  · simp [piece2, hL.le, fp, pw, cS_zero, sS_zero]; ring

/-- Continuity of the glued derivative, under the hypotheses of `glue_three` (`0 < L` and the
second matching condition `fp (κ (1 - r)) (lam (1 + r)) lam L = pw (κ t) (-(κ 0)) κ L`). -/
theorem glue_three_cont (κ : ℂ) (lam L : ℝ) (hL : 0 < L) (r t : ℂ)
    (hL2 : fp (κ * (1 - r)) ((lam : ℂ) * (1 + r)) lam L = pw (κ * t) (-(κ * 0)) κ L) :
    Continuous (piece2 0 (pw (κ * 1) (-(κ * r)) κ)
        (piece2 L (fp (κ * (1 - r)) ((lam : ℂ) * (1 + r)) lam) (pw (κ * t) (-(κ * 0)) κ))) := by
  refine continuous_piece2 (continuous_pw _ _ _)
    (continuous_piece2 (continuous_fp _ _ _) (continuous_pw _ _ _) hL2) ?_
  simp [piece2, hL.le, fp, pw, cS_zero, sS_zero]; ring

/-- Existence. For `0 < m`, `0 < ħ`, `0 < L`, `0 < E`, the explicit function
`psiF m ħ V₀ L E` is a scattering solution with amplitudes `rF m ħ V₀ L E` and
`tF m ħ V₀ L E`. -/
theorem isScattering_psiF {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hL : 0 < L)
    (hE : 0 < E) :
    IsScattering m ħ V₀ L E (psiF m ħ V₀ L E) (rF m ħ V₀ L E) (tF m ħ V₀ L E) := by
  have hk := kW_pos hm hħ hE
  have hW := cS_sq_sub (lamB m ħ V₀ E) L
  obtain ⟨m1, m2⟩ := solves_matching (kW m ħ E) (lamB m ħ V₀ E) (cS (lamB m ħ V₀ E) L)
    (sS (lamB m ħ V₀ E) L) hk hW (r := rF m ħ V₀ L E) (τ := tauF m ħ V₀ L E) rfl rfl
  have htau : tF m ħ V₀ L E * Complex.exp (Complex.I * kW m ħ E * L) = tauF m ħ V₀ L E := by
    rw [tF, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hL1 : fp (1 + rF m ħ V₀ L E) (Complex.I * kW m ħ E * (1 - rF m ħ V₀ L E))
      (lamB m ħ V₀ E) L = pw (tF m ħ V₀ L E) 0 (Complex.I * kW m ħ E) L := by
    simp only [fp, pw]
    linear_combination -m1 - htau
  have hL2 : fp (Complex.I * kW m ħ E * (1 - rF m ħ V₀ L E))
      ((lamB m ħ V₀ E : ℂ) * (1 + rF m ħ V₀ L E)) (lamB m ħ V₀ E) L
      = pw (Complex.I * kW m ħ E * tF m ħ V₀ L E) (-(Complex.I * kW m ħ E * 0))
        (Complex.I * kW m ħ E) L := by
    simp only [fp, pw]
    linear_combination -m2 - (Complex.I * kW m ħ E) * htau
  have hD := glue_three (Complex.I * kW m ħ E) (lamB m ħ V₀ E) L hL (rF m ħ V₀ L E)
    (tF m ħ V₀ L E) hL1 hL2
  have hderiv : deriv (psiF m ħ V₀ L E) = _ := funext fun x => (hD x).deriv
  have hkc : ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (kW m ħ E : ℂ) ^ 2 = (E : ℂ) := by
    have := kW_sq hm hħ hE
    exact_mod_cast this
  have hl : ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (lamB m ħ V₀ E : ℂ) = (V₀ : ℂ) - E := by
    have := lamB_mul (V₀ := V₀) (E := E) hm hħ
    exact_mod_cast this
  refine ⟨fun x => (hD x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hderiv]
    exact glue_three_cont (Complex.I * kW m ħ E) (lamB m ħ V₀ E) L hL (rF m ħ V₀ L E)
      (tF m ħ V₀ L E) hL2
  · intro x hx0 hxL
    rw [hderiv]
    have i2 := hasDerivAt_piece2_off (a := L)
      (hasDerivAt_fp (Complex.I * kW m ħ E * (1 - rF m ħ V₀ L E))
        ((lamB m ħ V₀ E : ℂ) * (1 + rF m ħ V₀ L E)) (lamB m ħ V₀ E) x)
      (hasDerivAt_pw (Complex.I * kW m ħ E * tF m ħ V₀ L E) (-(Complex.I * kW m ħ E * 0))
        (Complex.I * kW m ħ E) x) hxL
    have o2 := hasDerivAt_piece2_off (a := 0)
      (hasDerivAt_pw (Complex.I * kW m ħ E * 1) (-(Complex.I * kW m ħ E * rF m ħ V₀ L E))
        (Complex.I * kW m ħ E) x) i2 hx0
    refine ⟨_, o2, ?_⟩
    rcases lt_or_gt_of_ne hx0 with h0 | h0
    · have hV : Vpot V₀ L x = 0 := by simp [Vpot, not_lt.2 h0.le]
      simp only [psiF, piece2, if_pos h0.le, hV, pw_second, Complex.ofReal_zero]
      linear_combination (pw 1 (rF m ħ V₀ L E) (Complex.I * kW m ħ E) x) * hkc
        - ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (kW m ħ E : ℂ) ^ 2
          * pw 1 (rF m ħ V₀ L E) (Complex.I * kW m ħ E) x * Complex.I_sq
    · rcases lt_or_gt_of_ne hxL with h1 | h1
      · have hV : Vpot V₀ L x = V₀ := by simp [Vpot, h0, h1]
        simp only [psiF, piece2, if_neg (not_le.2 h0), if_pos h1.le, hV]
        rw [fp_second]
        linear_combination (-(fp (1 + rF m ħ V₀ L E)
          (Complex.I * kW m ħ E * (1 - rF m ħ V₀ L E)) (lamB m ħ V₀ E) x)) * hl
      · have hV : Vpot V₀ L x = 0 := by simp [Vpot, not_lt.2 h1.le]
        simp only [psiF, piece2, if_neg (not_le.2 h0), if_neg (not_le.2 h1), hV,
          Complex.ofReal_zero]
        have e : pw (Complex.I * kW m ħ E * (Complex.I * kW m ħ E * tF m ħ V₀ L E))
            (-(Complex.I * kW m ħ E * -(Complex.I * kW m ħ E * 0))) (Complex.I * kW m ħ E) x
            = (Complex.I * kW m ħ E) ^ 2 * pw (tF m ħ V₀ L E) 0 (Complex.I * kW m ħ E) x :=
          pw_second _ _ _ _
        rw [e]
        linear_combination (pw (tF m ħ V₀ L E) 0 (Complex.I * kW m ħ E) x) * hkc
          - ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (kW m ħ E : ℂ) ^ 2
            * pw (tF m ħ V₀ L E) 0 (Complex.I * kW m ħ E) x * Complex.I_sq
  · intro x hx
    simp only [psiF, piece2, if_pos hx.le, pw]; ring
  · intro x hx
    simp only [psiF, piece2, if_neg (not_le.2 (hL.trans hx)), if_neg (not_le.2 hx), pw]; ring

/-- Existence and uniqueness. Let `0 < m`, `0 < ħ`, `0 < L`, `0 < E`. There exist `ψ r t` with
`IsScattering m ħ V₀ L E ψ r t`; and whenever `IsScattering m ħ V₀ L E ψ₁ r₁ t₁` and
`IsScattering m ħ V₀ L E ψ₂ r₂ t₂`, then `r₁ = r₂`, `t₁ = t₂` and `ψ₁ = ψ₂`. -/
theorem scattering_exists_unique {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hL : 0 < L)
    (hE : 0 < E) :
    (∃ ψ r t, IsScattering m ħ V₀ L E ψ r t) ∧
    ∀ (ψ₁ ψ₂ : ℝ → ℂ) (r₁ r₂ t₁ t₂ : ℂ), IsScattering m ħ V₀ L E ψ₁ r₁ t₁ →
      IsScattering m ħ V₀ L E ψ₂ r₂ t₂ → r₁ = r₂ ∧ t₁ = t₂ ∧ ψ₁ = ψ₂ := by
  refine ⟨⟨_, _, _, isScattering_psiF hm hħ hL hE⟩, fun ψ₁ ψ₂ r₁ r₂ t₁ t₂ h₁ h₂ => ?_⟩
  obtain ⟨a1, b1, c1⟩ := h₁.closed_form hm hħ hL hE
  obtain ⟨a2, b2, c2⟩ := h₂.closed_form hm hħ hL hE
  exact ⟨a1.trans a2.symm, b1.trans b2.symm, c1.trans c2.symm⟩

/-! ## Transmission probability and flux conservation -/

/-- For `0 < m`, `0 < ħ`, `0 < E`:
`4 k ^ 2 / (4 k ^ 2 + (k ^ 2 + lam) ^ 2 S ^ 2) = Tprob m ħ V₀ L E` with `k = kW m ħ E`,
`lam = lamB m ħ V₀ E`, `S = sS lam L`. -/
theorem ratio_eq_Tprob {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) :
    4 * kW m ħ E ^ 2 / (4 * kW m ħ E ^ 2
      + (kW m ħ E ^ 2 + lamB m ħ V₀ E) ^ 2 * sS (lamB m ħ V₀ E) L ^ 2) = Tprob m ħ V₀ L E := by
  have hk2 : kW m ħ E ^ 2 = 2 * m * E / ħ ^ 2 := by
    have := kW_sq hm hħ hE
    field_simp at this ⊢
    linarith
  rw [hk2, Tprob, lamB]
  field_simp
  ring

/-- Transmission probability of the closed form. For `0 < m`, `0 < ħ`, `0 < E`:
`‖tF m ħ V₀ L E‖ ^ 2 = Tprob m ħ V₀ L E`. -/
theorem norm_tF_sq {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) :
    ‖tF m ħ V₀ L E‖ ^ 2 = Tprob m ħ V₀ L E := by
  have hk := kW_pos hm hħ hE
  rw [tF, norm_mul, Complex.norm_exp]
  have : (-(Complex.I * (kW m ħ E : ℂ) * (L : ℂ))).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one, tauF, Dden,
    norm_tau_sq _ _ _ _ hk (cS_sq_sub (lamB m ħ V₀ E) L), ratio_eq_Tprob hm hħ hE]

/-- Flux conservation for the closed form. For `0 < m`, `0 < ħ`, `0 < E`:
`‖rF m ħ V₀ L E‖ ^ 2 + ‖tF m ħ V₀ L E‖ ^ 2 = 1`. -/
theorem flux_closed_form {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) :
    ‖rF m ħ V₀ L E‖ ^ 2 + ‖tF m ħ V₀ L E‖ ^ 2 = 1 := by
  have hk := kW_pos hm hħ hE
  have hW := cS_sq_sub (lamB m ħ V₀ E) L
  rw [norm_tF_sq hm hħ hE, ← ratio_eq_Tprob hm hħ hE, rF, Dden, norm_r_sq _ _ _ _ hW]
  have hpos : 0 < 4 * kW m ħ E ^ 2
      + (kW m ħ E ^ 2 + lamB m ħ V₀ E) ^ 2 * sS (lamB m ħ V₀ E) L ^ 2 := by positivity
  field_simp
  ring

/-- `Tprob` lies in `(0, 1]`: for `0 < m`, `0 < ħ`, `0 < E`, `0 < Tprob m ħ V₀ L E ≤ 1`. -/
theorem Tprob_mem {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) :
    0 < Tprob m ħ V₀ L E ∧ Tprob m ħ V₀ L E ≤ 1 := by
  have h0 : 0 ≤ m * V₀ ^ 2 * sS (lamB m ħ V₀ E) L ^ 2 / (2 * ħ ^ 2 * E) := by positivity
  exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

/-- Scattering data. Let `0 < m`, `0 < ħ`, `0 < L`, `0 < E` and `IsScattering m ħ V₀ L E ψ r t`.
Then `r = (k ^ 2 + lam) S / D`, `t = (2 i k / D) exp (-(i k L))` with `k = kW m ħ E`,
`lam = lamB m ħ V₀ E`, `C = cS lam L`, `S = sS lam L`, `D = 2 i k C + (k ^ 2 - lam) S ≠ 0`;
moreover `‖r‖ ^ 2 + ‖t‖ ^ 2 = 1`, `‖t‖ ^ 2 = Tprob m ħ V₀ L E` and
`‖t‖ = ‖t exp (i k L)‖`. -/
theorem IsScattering.amplitudes {m ħ V₀ L E : ℝ} {ψ : ℝ → ℂ} {r t : ℂ} (hm : 0 < m)
    (hħ : 0 < ħ) (hL : 0 < L) (hE : 0 < E) (h : IsScattering m ħ V₀ L E ψ r t) :
    Dden m ħ V₀ L E ≠ 0 ∧
    r = ((kW m ħ E : ℂ) ^ 2 + (lamB m ħ V₀ E : ℂ)) * (sS (lamB m ħ V₀ E) L : ℂ)
      / (2 * Complex.I * (kW m ħ E : ℂ) * (cS (lamB m ħ V₀ E) L : ℂ)
        + ((kW m ħ E : ℂ) ^ 2 - (lamB m ħ V₀ E : ℂ)) * (sS (lamB m ħ V₀ E) L : ℂ)) ∧
    t = 2 * Complex.I * (kW m ħ E : ℂ)
      / (2 * Complex.I * (kW m ħ E : ℂ) * (cS (lamB m ħ V₀ E) L : ℂ)
        + ((kW m ħ E : ℂ) ^ 2 - (lamB m ħ V₀ E : ℂ)) * (sS (lamB m ħ V₀ E) L : ℂ))
      * Complex.exp (-(Complex.I * kW m ħ E * L)) ∧
    ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1 ∧ ‖t‖ ^ 2 = Tprob m ħ V₀ L E ∧
    ‖t‖ = ‖t * Complex.exp (Complex.I * kW m ħ E * L)‖ := by
  obtain ⟨hr, ht, -⟩ := h.closed_form hm hħ hL hE
  have hk := kW_pos hm hħ hE
  refine ⟨D_ne_zero _ _ _ _ hk (cS_sq_sub _ _), hr, ht, ?_, ?_, ?_⟩
  · rw [hr, ht]; exact flux_closed_form hm hħ hE
  · rw [ht]; exact norm_tF_sq hm hħ hE
  · rw [norm_mul, Complex.norm_exp]
    have : (Complex.I * (kW m ħ E : ℂ) * (L : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one]

/-! ## The function `(1 + α sinh x ^ 2)⁻¹` -/

/-- `Tfun α x = (1 + α (sinh x) ^ 2)⁻¹`. -/
def Tfun (α x : ℝ) : ℝ := (1 + α * Real.sinh x ^ 2)⁻¹

/-- `4 exp (-(2 x)) (sinh x) ^ 2 = (1 - exp (-(2 x))) ^ 2` for every real `x`. -/
theorem four_exp_sinh_sq (x : ℝ) :
    4 * Real.exp (-(2 * x)) * Real.sinh x ^ 2 = (1 - Real.exp (-(2 * x))) ^ 2 := by
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq, h2]
  linear_combination (Real.exp (-x) * Real.exp x + 1 - 2 * Real.exp (-x) ^ 2) * h1

/-- For `0 < α` and every real `x`, with `w = exp (-(2 x))`:
`Tfun α x = (4 / α) w ((4 / α) w + (1 - w) ^ 2)⁻¹`. -/
theorem Tfun_eq (α x : ℝ) (hα : 0 < α) :
    Tfun α x = 4 / α * Real.exp (-(2 * x))
      * (4 / α * Real.exp (-(2 * x)) + (1 - Real.exp (-(2 * x))) ^ 2)⁻¹ := by
  have hw := Real.exp_pos (-(2 * x))
  have key := four_exp_sinh_sq x
  have hd : 4 / α * Real.exp (-(2 * x)) + (1 - Real.exp (-(2 * x))) ^ 2
      = 4 / α * Real.exp (-(2 * x)) * (1 + α * Real.sinh x ^ 2) := by
    rw [← key]; field_simp
  have h1 : 0 < 1 + α * Real.sinh x ^ 2 := by positivity
  rw [hd, Tfun]
  field_simp

/-- Upper bound. For `0 < α` and `0 < x`:
`Tfun α x ≤ 4 / (α (1 - exp (-(2 x))) ^ 2) * exp (-(2 x))`. -/
theorem Tfun_upper (α x : ℝ) (hα : 0 < α) (hx : 0 < x) :
    Tfun α x ≤ 4 / (α * (1 - Real.exp (-(2 * x))) ^ 2) * Real.exp (-(2 * x)) := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have key := four_exp_sinh_sq x
  have hw := Real.exp_pos (-(2 * x))
  calc Tfun α x ≤ (α * Real.sinh x ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = _ := by rw [← key]; field_simp

/-- Lower bound. For `0 < α` and `0 ≤ x`: `4 / (α + 4) * exp (-(2 x)) ≤ Tfun α x`. -/
theorem Tfun_lower (α x : ℝ) (hα : 0 < α) (hx : 0 ≤ x) :
    4 / (α + 4) * Real.exp (-(2 * x)) ≤ Tfun α x := by
  have key := four_exp_sinh_sq x
  have hw := Real.exp_pos (-(2 * x))
  have hw1 : Real.exp (-(2 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 : 0 < 1 + α * Real.sinh x ^ 2 := by positivity
  rw [Tfun, ← one_div, le_div_iff₀ h1]
  have e : 4 / (α + 4) * Real.exp (-(2 * x)) * (1 + α * Real.sinh x ^ 2)
      = (4 * Real.exp (-(2 * x)) + α * (1 - Real.exp (-(2 * x))) ^ 2) / (α + 4) := by
    rw [← key]; field_simp
  rw [e, div_le_one (by positivity)]
  have h3 : (1 - Real.exp (-(2 * x))) ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hα.le]

/-- Exact criterion. For `0 < α` and every real `x`:
`Tfun α x ≤ (4 / α) exp (-(2 x)) ↔ 2 - 4 / α ≤ exp (-(2 x))`. -/
theorem Tfun_le_iff (α x : ℝ) (hα : 0 < α) :
    Tfun α x ≤ 4 / α * Real.exp (-(2 * x)) ↔ 2 - 4 / α ≤ Real.exp (-(2 * x)) := by
  have key := four_exp_sinh_sq x
  have hw := Real.exp_pos (-(2 * x))
  have h1 : 0 < 1 + α * Real.sinh x ^ 2 := by positivity
  rw [Tfun, inv_le_iff_one_le_mul₀ h1]
  have e : 4 / α * Real.exp (-(2 * x)) * (1 + α * Real.sinh x ^ 2)
      = 1 + Real.exp (-(2 * x)) * (4 / α - 2 + Real.exp (-(2 * x))) := by
    have : 4 / α * Real.exp (-(2 * x)) * (1 + α * Real.sinh x ^ 2)
        = 4 / α * Real.exp (-(2 * x)) + (1 - Real.exp (-(2 * x))) ^ 2 := by
      rw [← key]; field_simp
    rw [this]; ring
  rw [e]
  constructor
  · intro h
    have h2 : 0 ≤ Real.exp (-(2 * x)) * (4 / α - 2 + Real.exp (-(2 * x))) := by linarith
    have := (mul_nonneg_iff_of_pos_left hw).1 h2
    linarith
  · intro h
    have := mul_nonneg hw.le (show 0 ≤ 4 / α - 2 + Real.exp (-(2 * x)) by linarith)
    linarith

/-- For `0 < κ`: `exp (-(2 (κ L))) → 0` as `L → +∞`. -/
theorem tendsto_exp_neg_two_mul {κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun L : ℝ => Real.exp (-(2 * (κ * L)))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun L : ℝ => 2 * (κ * L)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (Filter.Tendsto.const_mul_atTop hκ
      Filter.tendsto_id)
  exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h1)

/-- For every real `α` (Lean division, `4 / 0 = 0`) and `0 < κ`, with `w L = exp (-(2 (κ L)))`:
`((4 / α) w L + (1 - w L) ^ 2)⁻¹ → 1` as `L → +∞`. -/
theorem tendsto_corr {α κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun L : ℝ => (4 / α * Real.exp (-(2 * (κ * L)))
      + (1 - Real.exp (-(2 * (κ * L)))) ^ 2)⁻¹) Filter.atTop (nhds 1) := by
  have hw := tendsto_exp_neg_two_mul hκ
  have := ((hw.const_mul (4 / α)).add ((tendsto_const_nhds.sub hw).pow 2)).inv₀
    (show (4 / α * 0 + ((1 : ℝ) - 0) ^ 2) ≠ 0 by norm_num)
  simpa using this

/-- Asymptotic ratio. For `0 < α`, `0 < κ`:
`Tfun α (κ L) / ((4 / α) exp (-(2 (κ L)))) → 1` as `L → +∞`. -/
theorem Tfun_ratio {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Filter.Tendsto (fun L : ℝ => Tfun α (κ * L) / (4 / α * Real.exp (-(2 * (κ * L)))))
      Filter.atTop (nhds 1) := by
  refine (tendsto_corr (α := α) hκ).congr (fun L => ?_)
  rw [Tfun_eq α (κ * L) hα]
  have := Real.exp_pos (-(2 * (κ * L)))
  field_simp

/-- Exponential decrease with width. For `0 < α`, `0 < κ`:
`-(log (Tfun α (κ L))) / L → 2 κ` as `L → +∞`. -/
theorem Tfun_log {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Filter.Tendsto (fun L : ℝ => -Real.log (Tfun α (κ * L)) / L) Filter.atTop
      (nhds (2 * κ)) := by
  have hg := tendsto_corr (α := α) hκ
  have hlog := hg.log one_ne_zero
  rw [Real.log_one] at hlog
  have hmain := tendsto_const_nhds (x := 2 * κ) |>.sub
    ((tendsto_const_nhds (x := Real.log (4 / α)) |>.add hlog).div_atTop Filter.tendsto_id)
  rw [sub_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with L hL
  have hw := Real.exp_pos (-(2 * (κ * L)))
  have hc : 0 < 4 / α := by positivity
  have hd : 0 < 4 / α * Real.exp (-(2 * (κ * L))) + (1 - Real.exp (-(2 * (κ * L)))) ^ 2 := by
    positivity
  rw [Tfun_eq α (κ * L) hα, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  simp only [id]
  field_simp
  ring

/-! ## Regime 1: tunnelling, `0 < E < V₀` -/

/-- Decay constant `kappaB m ħ V₀ E = √(2 m (V₀ - E)) / ħ` (`Real.sqrt` of a negative number is
`0` and division by `0` returns `0`; the results below assume `0 < m` and `E < V₀`, and `0 < ħ`
except `kappaB_sq`). -/
def kappaB (m ħ V₀ E : ℝ) : ℝ := Real.sqrt (2 * m * (V₀ - E)) / ħ

/-- For `0 < m`, `0 < ħ`, `E < V₀`: `0 < kappaB m ħ V₀ E`. -/
theorem kappaB_pos {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hEV : E < V₀) :
    0 < kappaB m ħ V₀ E :=
  div_pos (Real.sqrt_pos.2 (mul_pos (by positivity) (by linarith))) hħ

/-- For `0 < m`, `E < V₀`: `kappaB m ħ V₀ E ^ 2 = lamB m ħ V₀ E`. -/
theorem kappaB_sq {m ħ V₀ E : ℝ} (hm : 0 < m) (hEV : E < V₀) :
    kappaB m ħ V₀ E ^ 2 = lamB m ħ V₀ E := by
  unfold kappaB lamB
  rw [div_pow, Real.sq_sqrt (mul_pos (by positivity) (by linarith)).le]

/-- For `0 < m`, `0 < ħ`, `E < V₀` and every real `L`:
`sS (lamB m ħ V₀ E) L = sinh (κ L) / κ` with `κ = kappaB m ħ V₀ E`. -/
theorem sS_regime1 {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hEV : E < V₀) (L : ℝ) :
    sS (lamB m ħ V₀ E) L = Real.sinh (kappaB m ħ V₀ E * L) / kappaB m ħ V₀ E := by
  have hκ := kappaB_pos hm hħ hEV
  have hl : 0 < lamB m ħ V₀ E := by rw [← kappaB_sq hm hEV]; positivity
  have hs : Real.sqrt (lamB m ħ V₀ E) = kappaB m ħ V₀ E := by
    rw [← kappaB_sq hm hEV, Real.sqrt_sq hκ.le]
  simp only [sS, if_pos hl, hs]

/-- Transmission in regime 1. For `0 < m`, `0 < ħ`, `0 < E`, `E < V₀` and every real `L`:
`Tprob m ħ V₀ L E = (1 + V₀ ^ 2 / (4 E (V₀ - E)) * sinh (κ L) ^ 2)⁻¹`, `κ = kappaB m ħ V₀ E`. -/
theorem Tprob_regime1 {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) (hEV : E < V₀)
    (L : ℝ) :
    Tprob m ħ V₀ L E
      = (1 + V₀ ^ 2 / (4 * E * (V₀ - E)) * Real.sinh (kappaB m ħ V₀ E * L) ^ 2)⁻¹ := by
  have hκ := kappaB_pos hm hħ hEV
  have hVE : 0 < V₀ - E := by linarith
  rw [Tprob, sS_regime1 hm hħ hEV, div_pow, kappaB_sq hm hEV, lamB]
  congr 1
  field_simp
  ring

/-- For `0 < V₀`, `0 < E`, `E < V₀`: `0 < V₀ ^ 2 / (4 E (V₀ - E))`. -/
theorem alpha_pos {V₀ E : ℝ} (hV : 0 < V₀) (hE : 0 < E) (hEV : E < V₀) :
    0 < V₀ ^ 2 / (4 * E * (V₀ - E)) :=
  div_pos (by positivity) (mul_pos (by positivity) (by linarith))

/-- For `0 < V₀`, `0 < E`, `E < V₀`: `16 E (V₀ - E) / V₀ ^ 2 = 4 / (V₀ ^ 2 / (4 E (V₀ - E)))`. -/
theorem four_div_alpha {V₀ E : ℝ} (hV : 0 < V₀) (hE : 0 < E) (hEV : E < V₀) :
    16 * E * (V₀ - E) / V₀ ^ 2 = 4 / (V₀ ^ 2 / (4 * E * (V₀ - E))) := by
  have : 0 < V₀ - E := by linarith
  field_simp
  ring

/-- Regime 1, range. For `0 < m`, `0 < ħ`, `0 < V₀`, `0 < L`, `0 < E`, `E < V₀`:
`0 < Tprob m ħ V₀ L E` and `Tprob m ħ V₀ L E < 1`. -/
theorem Tprob_regime1_range {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hL : 0 < L) (hE : 0 < E) (hEV : E < V₀) :
    0 < Tprob m ħ V₀ L E ∧ Tprob m ħ V₀ L E < 1 := by
  rw [Tprob_regime1 hm hħ hE hEV]
  have hκ := kappaB_pos hm hħ hEV
  have hs : 0 < Real.sinh (kappaB m ħ V₀ E * L) := Real.sinh_pos_iff.2 (mul_pos hκ hL)
  have hα := alpha_pos hV hE hEV
  have hpos : 0 < V₀ ^ 2 / (4 * E * (V₀ - E)) * Real.sinh (kappaB m ħ V₀ E * L) ^ 2 := by
    positivity
  exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Regime 1, monotonicity. For `0 < m`, `0 < ħ`, `0 < V₀`, `0 < E`, `E < V₀`: the map
`L ↦ Tprob m ħ V₀ L E` is strictly decreasing on `(0, ∞)`. -/
theorem Tprob_regime1_strictAntiOn {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hE : 0 < E) (hEV : E < V₀) :
    StrictAntiOn (fun L => Tprob m ħ V₀ L E) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Tprob_regime1 hm hħ hE hEV]
  have hκ := kappaB_pos hm hħ hEV
  have hα := alpha_pos hV hE hEV
  have ha' : 0 < Real.sinh (kappaB m ħ V₀ E * a) := Real.sinh_pos_iff.2 (mul_pos hκ ha)
  have hlt : Real.sinh (kappaB m ħ V₀ E * a) < Real.sinh (kappaB m ħ V₀ E * b) :=
    Real.sinh_lt_sinh.2 (mul_lt_mul_of_pos_left hab hκ)
  have hsq : Real.sinh (kappaB m ħ V₀ E * a) ^ 2 < Real.sinh (kappaB m ħ V₀ E * b) ^ 2 := by
    nlinarith
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hsq hα]

/-- Regime 1, upper bound valid for every width. For `0 < m`, `0 < ħ`, `0 < V₀`, `0 < L`, `0 < E`,
`E < V₀`, with `α = V₀ ^ 2 / (4 E (V₀ - E))` and `κ = kappaB m ħ V₀ E`:
`Tprob m ħ V₀ L E ≤ 4 / (α (1 - exp (-2 κ L)) ^ 2) * exp (-2 κ L)`. -/
theorem Tprob_regime1_upper {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hL : 0 < L) (hE : 0 < E) (hEV : E < V₀) :
    Tprob m ħ V₀ L E ≤ 4 / (V₀ ^ 2 / (4 * E * (V₀ - E))
      * (1 - Real.exp (-2 * kappaB m ħ V₀ E * L)) ^ 2) * Real.exp (-2 * kappaB m ħ V₀ E * L) := by
  rw [Tprob_regime1 hm hħ hE hEV, show -2 * kappaB m ħ V₀ E * L
    = -(2 * (kappaB m ħ V₀ E * L)) by ring]
  exact Tfun_upper _ _ (alpha_pos hV hE hEV) (mul_pos (kappaB_pos hm hħ hEV) hL)

/-- Regime 1, exponential lower bound. For `0 < m`, `0 < ħ`, `0 < V₀`, `0 < L`, `0 < E`,
`E < V₀`, with `α = V₀ ^ 2 / (4 E (V₀ - E))` and `κ = kappaB m ħ V₀ E`:
`4 / (α + 4) * exp (-2 κ L) ≤ Tprob m ħ V₀ L E`. -/
theorem Tprob_regime1_lower {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hL : 0 < L) (hE : 0 < E) (hEV : E < V₀) :
    4 / (V₀ ^ 2 / (4 * E * (V₀ - E)) + 4) * Real.exp (-2 * kappaB m ħ V₀ E * L)
      ≤ Tprob m ħ V₀ L E := by
  rw [Tprob_regime1 hm hħ hE hEV, show -2 * kappaB m ħ V₀ E * L
    = -(2 * (kappaB m ħ V₀ E * L)) by ring]
  exact Tfun_lower _ _ (alpha_pos hV hE hEV) (mul_pos (kappaB_pos hm hħ hEV) hL).le

/-- Regime 1, exact criterion for the thick-barrier bound. For `0 < m`, `0 < ħ`, `0 < V₀`, `0 < E`,
`E < V₀` and every real `L`, with `κ = kappaB m ħ V₀ E`:
`Tprob m ħ V₀ L E ≤ 16 E (V₀ - E) / V₀ ^ 2 * exp (-2 κ L)` if and only if
`2 - 16 E (V₀ - E) / V₀ ^ 2 ≤ exp (-2 κ L)`. -/
theorem Tprob_regime1_le_iff {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hE : 0 < E) (hEV : E < V₀) (L : ℝ) :
    Tprob m ħ V₀ L E ≤ 16 * E * (V₀ - E) / V₀ ^ 2 * Real.exp (-2 * kappaB m ħ V₀ E * L) ↔
      2 - 16 * E * (V₀ - E) / V₀ ^ 2 ≤ Real.exp (-2 * kappaB m ħ V₀ E * L) := by
  rw [four_div_alpha hV hE hEV, Tprob_regime1 hm hħ hE hEV, show -2 * kappaB m ħ V₀ E * L
    = -(2 * (kappaB m ħ V₀ E * L)) by ring]
  exact Tfun_le_iff _ _ (alpha_pos hV hE hEV)

/-- Regime 1, when the thick-barrier bound holds for every width. For `0 < m`, `0 < ħ`, `0 < V₀`,
`0 < E`, `E < V₀`, with `κ = kappaB m ħ V₀ E`: the bound
`Tprob m ħ V₀ L E ≤ 16 E (V₀ - E) / V₀ ^ 2 * exp (-2 κ L)` holds for every `L > 0` if and only
if `V₀ ^ 2 ≤ 8 E (V₀ - E)`. -/
theorem Tprob_regime1_bound_all_iff {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hE : 0 < E) (hEV : E < V₀) :
    (∀ L : ℝ, 0 < L →
      Tprob m ħ V₀ L E ≤ 16 * E * (V₀ - E) / V₀ ^ 2 * Real.exp (-2 * kappaB m ħ V₀ E * L)) ↔
      V₀ ^ 2 ≤ 8 * E * (V₀ - E) := by
  simp only [Tprob_regime1_le_iff hm hħ hV hE hEV]
  have hκ := kappaB_pos hm hħ hEV
  have hc : 2 ≤ 16 * E * (V₀ - E) / V₀ ^ 2 ↔ V₀ ^ 2 ≤ 8 * E * (V₀ - E) := by
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [← hc]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hw := tendsto_exp_neg_two_mul hκ
    have hev := (hw.eventually (gt_mem_nhds (show (0 : ℝ) < 2 - 16 * E * (V₀ - E) / V₀ ^ 2 by
      linarith))).and (Filter.eventually_gt_atTop (0 : ℝ))
    obtain ⟨L, hL1, hL2⟩ := hev.exists
    have := h L hL2
    rw [show -2 * kappaB m ħ V₀ E * L = -(2 * (kappaB m ħ V₀ E * L)) by ring] at this
    linarith
  · intro h L _
    have := Real.exp_pos (-2 * kappaB m ħ V₀ E * L)
    linarith

/-- Regime 1, asymptotic ratio. For `0 < m`, `0 < ħ`, `0 < V₀`, `0 < E`, `E < V₀`, with
`κ = kappaB m ħ V₀ E`:
`Tprob m ħ V₀ L E / (16 E (V₀ - E) / V₀ ^ 2 * exp (-2 κ L)) → 1` as `L → +∞`. -/
theorem Tprob_regime1_ratio {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hE : 0 < E) (hEV : E < V₀) :
    Filter.Tendsto (fun L => Tprob m ħ V₀ L E
      / (16 * E * (V₀ - E) / V₀ ^ 2 * Real.exp (-2 * kappaB m ħ V₀ E * L)))
      Filter.atTop (nhds 1) := by
  refine (Tfun_ratio (alpha_pos hV hE hEV) (kappaB_pos hm hħ hEV)).congr (fun L => ?_)
  rw [four_div_alpha hV hE hEV, Tprob_regime1 hm hħ hE hEV, show -2 * kappaB m ħ V₀ E * L
    = -(2 * (kappaB m ħ V₀ E * L)) by ring]
  rfl

/-- Regime 1, decay rate. For `0 < m`, `0 < ħ`, `0 < V₀`, `0 < E`, `E < V₀`:
`-(log (Tprob m ħ V₀ L E)) / L → 2 kappaB m ħ V₀ E` as `L → +∞`. -/
theorem Tprob_regime1_log {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hE : 0 < E) (hEV : E < V₀) :
    Filter.Tendsto (fun L => -Real.log (Tprob m ħ V₀ L E) / L) Filter.atTop
      (nhds (2 * kappaB m ħ V₀ E)) := by
  refine (Tfun_log (alpha_pos hV hE hEV) (kappaB_pos hm hħ hEV)).congr (fun L => ?_)
  rw [Tprob_regime1 hm hħ hE hEV]
  rfl

/-- `kappaB (1/2) 1 10 1 = 3`. -/
theorem kappaB_example : kappaB (1 / 2) 1 10 1 = 3 := by
  unfold kappaB
  rw [show (2 : ℝ) * (1 / 2) * (10 - 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Counterexample to the bound `T ≤ 16 E (V₀ - E) / V₀ ^ 2 * exp (-2 κ L)` for all widths. With
`m = 1/2`, `ħ = 1`, `V₀ = 10`, `E = 1`, `L = 1`: `κ = 3`, `V₀ ^ 2 = 100 > 72 = 8 E (V₀ - E)`, the
bound fails at `L = 1`, and the scattering solution there has `‖t‖ ^ 2` strictly above the bound. -/
theorem regime1_counterexample :
    kappaB (1 / 2) 1 10 1 = 3 ∧ (8 : ℝ) * 1 * (10 - 1) < 10 ^ 2 ∧
    ¬ (Tprob (1 / 2) 1 10 1 1
        ≤ 16 * 1 * (10 - 1) / 10 ^ 2 * Real.exp (-2 * kappaB (1 / 2) 1 10 1 * 1)) ∧
    ∃ (ψ : ℝ → ℂ) (r t : ℂ), IsScattering (1 / 2) 1 10 1 1 ψ r t ∧
      16 * 1 * (10 - 1) / 10 ^ 2 * Real.exp (-2 * kappaB (1 / 2) 1 10 1 * 1) < ‖t‖ ^ 2 := by
  have hfail : ¬ (Tprob (1 / 2) 1 10 1 1
      ≤ 16 * 1 * (10 - 1) / 10 ^ 2 * Real.exp (-2 * kappaB (1 / 2) 1 10 1 * 1)) := by
    rw [Tprob_regime1_le_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), kappaB_example]
    intro h
    have h6 := Real.add_one_le_exp 6
    have hm : Real.exp (-2 * 3 * 1) * Real.exp 6 = 1 := by rw [← Real.exp_add]; norm_num
    norm_num at h hm
    nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos 6).le]
  refine ⟨kappaB_example, by norm_num, hfail, _, _, _, isScattering_psiF (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [norm_tF_sq (by norm_num) (by norm_num) (by norm_num)]
  exact lt_of_not_ge hfail

/-! ## Regime 2: `E = V₀`, and continuity across it -/

/-- Transmission at `E = V₀`. For `0 < ħ` and every real `m`, `V₀`, `L`:
`Tprob m ħ V₀ L V₀ = (1 + m V₀ L ^ 2 / (2 ħ ^ 2))⁻¹`. -/
theorem Tprob_regime2 {m ħ V₀ : ℝ} (hħ : 0 < ħ) (L : ℝ) :
    Tprob m ħ V₀ L V₀ = (1 + m * V₀ * L ^ 2 / (2 * ħ ^ 2))⁻¹ := by
  have hl : lamB m ħ V₀ V₀ = 0 := by simp [lamB]
  rw [Tprob, hl]
  simp only [sS, lt_irrefl, if_false, if_true]
  field_simp

/-- Generic limit. Let `φ : ℝ → ℝ` with `HasDerivAt φ 1 0` and `φ 0 = 0`, `u : ℝ → ℝ` with
`u → 0` along a filter `l` and `0 < u x` eventually along `l`, and `L : ℝ`. Then
`φ (u x * L) / u x → L` along `l`. -/
theorem tendsto_div_of_hasDerivAt {φ u : ℝ → ℝ} {l : Filter ℝ} (hφ : HasDerivAt φ 1 0)
    (hφ0 : φ 0 = 0) (hu : Filter.Tendsto u l (nhds 0)) (hu' : ∀ᶠ x in l, 0 < u x) (L : ℝ) :
    Filter.Tendsto (fun x => φ (u x * L) / u x) l (nhds L) := by
  by_cases hL : L = 0
  · subst hL; simpa [hφ0] using tendsto_const_nhds
  have hslope := hφ.tendsto_slope_zero
  simp only [zero_add, hφ0, sub_zero, smul_eq_mul] at hslope
  have hv : Filter.Tendsto (fun x => u x * L) l (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hu.mul_const L, ?_⟩
    filter_upwards [hu'] with x hx
    exact mul_ne_zero hx.ne' hL
  have := (hslope.comp hv).const_mul L
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hu'] with x hx
  simp only [Function.comp]
  field_simp

/-- `sinh (κ L) / κ → L` as `κ → 0` from the right, for every real `L`. -/
theorem tendsto_sinh_div (L : ℝ) :
    Filter.Tendsto (fun κ : ℝ => Real.sinh (κ * L) / κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  have h1 : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  exact tendsto_div_of_hasDerivAt h1 Real.sinh_zero
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id) self_mem_nhdsWithin L

/-- `sin (q L) / q → L` as `q → 0` from the right, for every real `L`. -/
theorem tendsto_sin_div (L : ℝ) :
    Filter.Tendsto (fun q : ℝ => Real.sin (q * L) / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  have h1 : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  exact tendsto_div_of_hasDerivAt h1 Real.sin_zero
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id) self_mem_nhdsWithin L

/-- Continuity of the odd fundamental solution in the parameter at `lam = 0`: for every real
`L`, `lam ↦ sS lam L` is continuous at `0`. -/
theorem continuousAt_sS_zero (L : ℝ) : ContinuousAt (fun lam => sS lam L) 0 := by
  have h0 : sS 0 L = L := by simp [sS]
  rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic,
    ← continuousWithinAt_Ioi_iff_Ici]
  constructor
  · have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hu : Filter.Tendsto (fun lam : ℝ => Real.sqrt (-lam)) (nhdsWithin 0 (Set.Iio 0))
        (nhds 0) := by
      have := ((Real.continuous_sqrt.comp continuous_neg).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 0))
      simpa using this
    have hu' : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Iio 0), 0 < Real.sqrt (-lam) := by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact Real.sqrt_pos.2 (by simpa using hlam)
    have := tendsto_div_of_hasDerivAt hs Real.sin_zero hu hu' L
    show Filter.Tendsto (fun lam => sS lam L) _ (nhds (sS 0 L))
    rw [h0]
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam' : lam < 0 := hlam
    simp [sS, not_lt.2 hlam'.le, hlam'.ne]
  · have hs : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
    have hu : Filter.Tendsto (fun lam : ℝ => Real.sqrt lam) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have hu' : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Real.sqrt lam := by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact Real.sqrt_pos.2 hlam
    have := tendsto_div_of_hasDerivAt hs Real.sinh_zero hu hu' L
    show Filter.Tendsto (fun lam => sS lam L) _ (nhds (sS 0 L))
    rw [h0]
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam' : 0 < lam := hlam
    simp [sS, hlam']

/-- Continuity of the unified transmission probability across `E = V₀`. For `0 < m`, `0 < ħ`,
`0 < V₀` and every real `L`, the map `E ↦ Tprob m ħ V₀ L E` is continuous at `E = V₀`. -/
theorem Tprob_continuousAt {m ħ V₀ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀) (L : ℝ) :
    ContinuousAt (fun E => Tprob m ħ V₀ L E) V₀ := by
  have hlam : ContinuousAt (fun E => lamB m ħ V₀ E) V₀ := by
    unfold lamB; fun_prop
  have hS : ContinuousAt (fun E => sS (lamB m ħ V₀ E) L) V₀ :=
    ContinuousAt.comp_of_eq (continuousAt_sS_zero L) hlam (by simp [lamB])
  have hden : (2 * ħ ^ 2 * V₀) ≠ 0 := by positivity
  have hq := (continuousAt_const (y := m * V₀ ^ 2)).mul (hS.pow 2) |>.div
    ((continuousAt_const (y := 2 * ħ ^ 2)).mul continuousAt_id) hden
  have hpos : 0 ≤ m * V₀ ^ 2 * sS (lamB m ħ V₀ V₀) L ^ 2 / (2 * ħ ^ 2 * V₀) := by positivity
  exact (continuousAt_const.add hq).inv₀ (by simp only [Pi.div_apply, id]; linarith)

/-! ## Regime 3: above the barrier, `V₀ < E` -/

/-- Wave number above the barrier, `qB m ħ V₀ E = √(2 m (E - V₀)) / ħ` (`Real.sqrt` of a negative
number is `0` and division by `0` returns `0`; the results below assume `0 < m` and `V₀ < E`, and
`0 < ħ` except `qB_sq`). -/
def qB (m ħ V₀ E : ℝ) : ℝ := Real.sqrt (2 * m * (E - V₀)) / ħ

/-- For `0 < m`, `0 < ħ`, `V₀ < E`: `0 < qB m ħ V₀ E`. -/
theorem qB_pos {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hVE : V₀ < E) : 0 < qB m ħ V₀ E :=
  div_pos (Real.sqrt_pos.2 (mul_pos (by positivity) (by linarith))) hħ

/-- For `0 < m`, `V₀ < E`: `qB m ħ V₀ E ^ 2 = -lamB m ħ V₀ E`. -/
theorem qB_sq {m ħ V₀ E : ℝ} (hm : 0 < m) (hVE : V₀ < E) :
    qB m ħ V₀ E ^ 2 = -lamB m ħ V₀ E := by
  unfold qB lamB
  rw [div_pow, Real.sq_sqrt (mul_pos (by positivity) (by linarith)).le]
  ring

/-- For `0 < m`, `0 < ħ`, `V₀ < E` and every real `L`:
`sS (lamB m ħ V₀ E) L = sin (q L) / q` with `q = qB m ħ V₀ E`. -/
theorem sS_regime3 {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hVE : V₀ < E) (L : ℝ) :
    sS (lamB m ħ V₀ E) L = Real.sin (qB m ħ V₀ E * L) / qB m ħ V₀ E := by
  have hq := qB_pos hm hħ hVE
  have hl : lamB m ħ V₀ E < 0 := by
    have := qB_sq (ħ := ħ) hm hVE; nlinarith
  have hs : Real.sqrt (-lamB m ħ V₀ E) = qB m ħ V₀ E := by
    rw [← qB_sq hm hVE, Real.sqrt_sq hq.le]
  simp only [sS, if_neg (not_lt.2 hl.le), if_neg hl.ne, hs]

/-- Transmission in regime 3. For `0 < m`, `0 < ħ`, `0 < V₀`, `V₀ < E` and every real `L`:
`Tprob m ħ V₀ L E = (1 + V₀ ^ 2 / (4 E (E - V₀)) * sin (q L) ^ 2)⁻¹`, `q = qB m ħ V₀ E`. -/
theorem Tprob_regime3 {m ħ V₀ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀) (hVE : V₀ < E)
    (L : ℝ) :
    Tprob m ħ V₀ L E
      = (1 + V₀ ^ 2 / (4 * E * (E - V₀)) * Real.sin (qB m ħ V₀ E * L) ^ 2)⁻¹ := by
  have hq := qB_pos hm hħ hVE
  have hEV : 0 < E - V₀ := by linarith
  have hE : 0 < E := by linarith
  have hVE' : V₀ - E ≠ 0 := (sub_neg.2 hVE).ne
  rw [Tprob, sS_regime3 hm hħ hVE, div_pow, qB_sq hm hVE, lamB]
  congr 1
  field_simp
  ring

/-- Resonances. For `0 < m`, `0 < ħ`, `0 < V₀`, `0 < L`, `V₀ < E`: `Tprob m ħ V₀ L E = 1` if and
only if `qB m ħ V₀ E * L = n π` for some natural number `n ≥ 1`. -/
theorem Tprob_regime3_eq_one_iff {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hV : 0 < V₀)
    (hL : 0 < L) (hVE : V₀ < E) :
    Tprob m ħ V₀ L E = 1 ↔ ∃ n : ℕ, 1 ≤ n ∧ qB m ħ V₀ E * L = n * Real.pi := by
  have hq := qB_pos hm hħ hVE
  have hβ : 0 < V₀ ^ 2 / (4 * E * (E - V₀)) :=
    div_pos (by positivity) (mul_pos (by linarith) (by linarith))
  rw [Tprob_regime3 hm hħ hV hVE, inv_eq_one]
  constructor
  · intro h
    have h1 : V₀ ^ 2 / (4 * E * (E - V₀)) * Real.sin (qB m ħ V₀ E * L) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hβ.ne'
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    have hqL : 0 < qB m ħ V₀ E * L := mul_pos hq hL
    have hnpos : (0 : ℝ) < n := by
      by_contra hc
      push_neg at hc
      nlinarith [Real.pi_pos]
    have hn0 : 0 < n := by exact_mod_cast hnpos
    refine ⟨n.toNat, by omega, ?_⟩
    have e : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn0.le
    rw [e, hn]
  · rintro ⟨n, -, hn⟩
    rw [hn, Real.sin_nat_mul_pi]
    ring

/-! ## General solution of the free equation -/

/-- For `c : ℂ` and real `x`: `y ↦ exp (c y)` has derivative `c exp (c x)` at `x`. -/
theorem hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (c * Complex.exp (c * x)) x := by
  have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have := (hid.const_mul c).cexp
  convert this using 1
  ring

/-- General solution of `ψ'' = -k ^ 2 ψ` on an open preconnected set. Let `k ≠ 0`, `U ⊆ ℝ` open
and preconnected, `ψ : ℝ → ℂ` differentiable at every point of `U`, and let `deriv ψ` have
derivative `-k ^ 2 ψ x` at every `x ∈ U`. Then there are `A B : ℂ` with
`ψ x = A exp (i k x) + B exp (-(i k x))` for every `x ∈ U`. -/
theorem free_solution_on {k : ℝ} (hk : k ≠ 0) {ψ : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hψ : ∀ x ∈ U, DifferentiableAt ℝ ψ x)
    (h2 : ∀ x ∈ U, HasDerivAt (deriv ψ) (-(k : ℂ) ^ 2 * ψ x) x) :
    ∃ A B : ℂ, ∀ x ∈ U, ψ x = A * Complex.exp (Complex.I * k * x)
      + B * Complex.exp (-(Complex.I * k * x)) := by
  rcases U.eq_empty_or_nonempty with hE | ⟨x0, hx0⟩
  · exact ⟨0, 0, fun x hx => by simp [hE] at hx⟩
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  have hP : ∀ x ∈ U, HasDerivAt (fun y => (deriv ψ y + Complex.I * k * ψ y)
      * Complex.exp (-(Complex.I * k) * y)) 0 x := by
    intro x hx
    have := ((h2 x hx).add ((hψ x hx).hasDerivAt.const_mul (Complex.I * k))).mul
      (hasDerivAt_cexp_mul (-(Complex.I * k)) x)
    convert this using 1
    simp only [Pi.add_apply]
    linear_combination ((k : ℂ) ^ 2 * ψ x * Complex.exp (-(Complex.I * k) * x)) * Complex.I_sq
  have hQ : ∀ x ∈ U, HasDerivAt (fun y => (deriv ψ y - Complex.I * k * ψ y)
      * Complex.exp (Complex.I * k * y)) 0 x := by
    intro x hx
    have := ((h2 x hx).sub ((hψ x hx).hasDerivAt.const_mul (Complex.I * k))).mul
      (hasDerivAt_cexp_mul (Complex.I * k) x)
    convert this using 1
    simp only [Pi.sub_apply]
    linear_combination ((k : ℂ) ^ 2 * ψ x * Complex.exp (Complex.I * k * x)) * Complex.I_sq
  refine ⟨(deriv ψ x0 + Complex.I * k * ψ x0) * Complex.exp (-(Complex.I * k) * x0)
      / (2 * Complex.I * k),
    -((deriv ψ x0 - Complex.I * k * ψ x0) * Complex.exp (Complex.I * k * x0))
      / (2 * Complex.I * k), fun x hx => ?_⟩
  have e1 := const_of_hasDerivAt_zero hU hU' hP hx hx0
  have e2 := const_of_hasDerivAt_zero hU hU' hQ hx hx0
  simp only at e1 e2
  rw [← e1, ← e2]
  have he : Complex.exp (Complex.I * k * x) * Complex.exp (-(Complex.I * k * x)) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [neg_mul]
  field_simp
  linear_combination (-(2 * Complex.I * k * ψ x)) * he

/-- From the free stationary equation to `ψ'' = -k ^ 2 ψ`. Let `0 < m`, `0 < ħ`, `0 < E`, `a : ℂ`
and `w : ℂ` with `-(ħ ^ 2 / (2 m)) a = E w`. Then `a = -(kW m ħ E) ^ 2 w`. -/
theorem free_second {m ħ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) {a w : ℂ}
    (h : -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * a = (E : ℂ) * w) :
    a = -(kW m ħ E : ℂ) ^ 2 * w := by
  have hc : ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) ≠ 0 := by
    have : ħ ^ 2 / (2 * m) ≠ 0 := by positivity
    exact_mod_cast this
  have hkc : ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * (kW m ħ E : ℂ) ^ 2 = (E : ℂ) := by
    have := kW_sq hm hħ hE
    exact_mod_cast this
  apply mul_left_cancel₀ hc
  linear_combination -h + w * hkc

/-- General solution on `(-∞, 0)`. Let `0 < m`, `0 < ħ`, `0 < E`, `ψ : ℝ → ℂ` differentiable, and
for every `x < 0` let `deriv ψ` have a derivative `a` at `x` with
`-(ħ ^ 2 / (2 m)) a = E ψ x` (the stationary equation with zero potential). Then there are
`A B : ℂ` with `ψ x = A exp (i k x) + B exp (-(i k x))` for every `x < 0`, `k = kW m ħ E`. -/
theorem free_general_solution {m ħ E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E)
    {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (hode : ∀ x : ℝ, x < 0 → ∃ a : ℂ, HasDerivAt (deriv ψ) a x ∧
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * a = (E : ℂ) * ψ x) :
    ∃ A B : ℂ, ∀ x : ℝ, x < 0 → ψ x = A * Complex.exp (Complex.I * kW m ħ E * x)
      + B * Complex.exp (-(Complex.I * kW m ħ E * x)) := by
  obtain ⟨A, B, h⟩ := free_solution_on (kW_pos hm hħ hE).ne' isOpen_Iio isPreconnected_Iio
    (fun x _ => hψ x) (fun x hx => by
      obtain ⟨a, ha, hode'⟩ := hode x hx
      rw [← free_second hm hħ hE hode']
      exact ha)
  exact ⟨A, B, fun x hx => h x hx⟩

/-- Outside the barrier every solution is a superposition of plane waves. Let `0 < m`, `0 < ħ`,
`0 < L`, `0 < E`, `ψ : ℝ → ℂ` differentiable, and at every `x ≠ 0`, `x ≠ L` let `deriv ψ` have a
derivative `a` at `x` with `-(ħ ^ 2 / (2 m)) a + V x ψ x = E ψ x`, `V = Vpot V₀ L`. Then there are
`A B A' B' : ℂ` with `ψ x = A exp (i k x) + B exp (-(i k x))` for `x < 0` and
`ψ x = A' exp (i k x) + B' exp (-(i k x))` for `L < x`, `k = kW m ħ E`. (In `IsScattering`, the
fields `left` and `right` impose `A = 1` and `B' = 0`; this theorem does not use them.) -/
theorem outside_general_form {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hL : 0 < L)
    (hE : 0 < E) {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (hode : ∀ x : ℝ, x ≠ 0 → x ≠ L → ∃ a : ℂ, HasDerivAt (deriv ψ) a x ∧
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * a + (Vpot V₀ L x : ℂ) * ψ x = (E : ℂ) * ψ x) :
    ∃ A B A' B' : ℂ,
      (∀ x : ℝ, x < 0 → ψ x = A * Complex.exp (Complex.I * kW m ħ E * x)
        + B * Complex.exp (-(Complex.I * kW m ħ E * x))) ∧
      (∀ x : ℝ, L < x → ψ x = A' * Complex.exp (Complex.I * kW m ħ E * x)
        + B' * Complex.exp (-(Complex.I * kW m ħ E * x))) := by
  obtain ⟨A, B, h1⟩ := free_solution_on (kW_pos hm hħ hE).ne' isOpen_Iio isPreconnected_Iio
    (fun x _ => hψ x) (fun x (hx : x < 0) => by
      obtain ⟨a, ha, hode'⟩ := hode x hx.ne (by linarith)
      have hV : Vpot V₀ L x = 0 := by simp [Vpot, not_lt.2 hx.le]
      rw [hV, Complex.ofReal_zero, zero_mul, add_zero] at hode'
      rw [← free_second hm hħ hE hode']
      exact ha)
  obtain ⟨A', B', h2⟩ := free_solution_on (kW_pos hm hħ hE).ne' isOpen_Ioi isPreconnected_Ioi
    (fun x _ => hψ x) (fun x (hx : L < x) => by
      obtain ⟨a, ha, hode'⟩ := hode x (by linarith) hx.ne'
      have hV : Vpot V₀ L x = 0 := by simp [Vpot, not_lt.2 hx.le]
      rw [hV, Complex.ofReal_zero, zero_mul, add_zero] at hode'
      rw [← free_second hm hħ hE hode']
      exact ha)
  exact ⟨A, B, A', B', fun x hx => h1 x hx, fun x hx => h2 x hx⟩

/-! ## Flagship -/

/-- Rectangular barrier, complete statement. Let `0 < m`, `0 < ħ`, `0 < V₀`, `0 < L`, `0 < E`;
write `k = kW m ħ E`, `lam = lamB m ħ V₀ E`, `C = cS lam L`, `S = sS lam L`,
`D = 2 i k C + (k ^ 2 - lam) S`, `κ = kappaB m ħ V₀ E`, `q = qB m ħ V₀ E`. Then:
1. a scattering solution exists, and any two scattering solutions have equal `r`, equal `t` and
   are equal functions;
2. every scattering solution has `r = (k ^ 2 + lam) S / D`, `t = (2 i k / D) exp (-(i k L))`,
   `‖r‖ ^ 2 + ‖t‖ ^ 2 = 1` and `‖t‖ ^ 2 = Tprob m ħ V₀ L E
   = (1 + m V₀ ^ 2 S ^ 2 / (2 ħ ^ 2 E))⁻¹`;
3. if `E < V₀`: `‖t‖ ^ 2 = (1 + V₀ ^ 2 / (4 E (V₀ - E)) sinh (κ L) ^ 2)⁻¹` for every scattering
   solution, `0 < Tprob m ħ V₀ L E < 1`, `L' ↦ Tprob m ħ V₀ L' E` is strictly decreasing on
   `(0, ∞)`, the upper bound `4 / (α (1 - exp (-2 κ L)) ^ 2) * exp (-2 κ L)` and the lower bound
   `4 / (α + 4) * exp (-2 κ L)` hold with `α = V₀ ^ 2 / (4 E (V₀ - E))`, the ratio
   `Tprob / (16 E (V₀ - E) / V₀ ^ 2 * exp (-2 κ L'))` tends to `1` and `-(log Tprob) / L'` tends
   to `2 κ` as `L' → +∞`, the bound `Tprob ≤ 16 E (V₀ - E) / V₀ ^ 2 * exp (-2 κ L)` holds iff
   `2 - 16 E (V₀ - E) / V₀ ^ 2 ≤ exp (-2 κ L)`, and it holds for every width iff
   `V₀ ^ 2 ≤ 8 E (V₀ - E)`;
4. if `E = V₀`: `‖t‖ ^ 2 = (1 + m V₀ L ^ 2 / (2 ħ ^ 2))⁻¹` for every scattering solution; and
   (for every `E`) `E' ↦ Tprob m ħ V₀ L E'` is continuous at `V₀`;
5. if `V₀ < E`: `‖t‖ ^ 2 = (1 + V₀ ^ 2 / (4 E (E - V₀)) sin (q L) ^ 2)⁻¹` for every scattering
   solution, and `Tprob m ħ V₀ L E = 1` iff `q L = n π` for a natural number `n ≥ 1`;
6. the parameters `m = 1/2`, `ħ = 1`, `V₀ = 10`, `E = 1`, `L = 1` give a scattering solution with
   `‖t‖ ^ 2 > 16 E (V₀ - E) / V₀ ^ 2 * exp (-2 κ L)` (here `κ = 3`). -/
theorem Q0070_rectangular_barrier_tunneling_complete {m ħ V₀ L E : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    (hV : 0 < V₀) (hL : 0 < L) (hE : 0 < E) :
    ((∃ ψ r t, IsScattering m ħ V₀ L E ψ r t) ∧
      ∀ (ψ₁ ψ₂ : ℝ → ℂ) (r₁ r₂ t₁ t₂ : ℂ), IsScattering m ħ V₀ L E ψ₁ r₁ t₁ →
        IsScattering m ħ V₀ L E ψ₂ r₂ t₂ → r₁ = r₂ ∧ t₁ = t₂ ∧ ψ₁ = ψ₂) ∧
    (∀ (ψ : ℝ → ℂ) (r t : ℂ), IsScattering m ħ V₀ L E ψ r t →
      r = ((kW m ħ E : ℂ) ^ 2 + (lamB m ħ V₀ E : ℂ)) * (sS (lamB m ħ V₀ E) L : ℂ)
        / (2 * Complex.I * (kW m ħ E : ℂ) * (cS (lamB m ħ V₀ E) L : ℂ)
          + ((kW m ħ E : ℂ) ^ 2 - (lamB m ħ V₀ E : ℂ)) * (sS (lamB m ħ V₀ E) L : ℂ)) ∧
      t = 2 * Complex.I * (kW m ħ E : ℂ)
        / (2 * Complex.I * (kW m ħ E : ℂ) * (cS (lamB m ħ V₀ E) L : ℂ)
          + ((kW m ħ E : ℂ) ^ 2 - (lamB m ħ V₀ E : ℂ)) * (sS (lamB m ħ V₀ E) L : ℂ))
        * Complex.exp (-(Complex.I * kW m ħ E * L)) ∧
      ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1 ∧ ‖t‖ ^ 2 = Tprob m ħ V₀ L E ∧
      Tprob m ħ V₀ L E = (1 + m * V₀ ^ 2 * sS (lamB m ħ V₀ E) L ^ 2 / (2 * ħ ^ 2 * E))⁻¹) ∧
    (E < V₀ →
      (∀ (ψ : ℝ → ℂ) (r t : ℂ), IsScattering m ħ V₀ L E ψ r t →
        ‖t‖ ^ 2 = (1 + V₀ ^ 2 / (4 * E * (V₀ - E)) * Real.sinh (kappaB m ħ V₀ E * L) ^ 2)⁻¹) ∧
      (0 < Tprob m ħ V₀ L E ∧ Tprob m ħ V₀ L E < 1) ∧
      StrictAntiOn (fun L' => Tprob m ħ V₀ L' E) (Set.Ioi 0) ∧
      Tprob m ħ V₀ L E ≤ 4 / (V₀ ^ 2 / (4 * E * (V₀ - E))
        * (1 - Real.exp (-2 * kappaB m ħ V₀ E * L)) ^ 2) * Real.exp (-2 * kappaB m ħ V₀ E * L) ∧
      4 / (V₀ ^ 2 / (4 * E * (V₀ - E)) + 4) * Real.exp (-2 * kappaB m ħ V₀ E * L)
        ≤ Tprob m ħ V₀ L E ∧
      Filter.Tendsto (fun L' => Tprob m ħ V₀ L' E
        / (16 * E * (V₀ - E) / V₀ ^ 2 * Real.exp (-2 * kappaB m ħ V₀ E * L')))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun L' => -Real.log (Tprob m ħ V₀ L' E) / L') Filter.atTop
        (nhds (2 * kappaB m ħ V₀ E)) ∧
      (Tprob m ħ V₀ L E ≤ 16 * E * (V₀ - E) / V₀ ^ 2 * Real.exp (-2 * kappaB m ħ V₀ E * L) ↔
        2 - 16 * E * (V₀ - E) / V₀ ^ 2 ≤ Real.exp (-2 * kappaB m ħ V₀ E * L)) ∧
      ((∀ L' : ℝ, 0 < L' → Tprob m ħ V₀ L' E
          ≤ 16 * E * (V₀ - E) / V₀ ^ 2 * Real.exp (-2 * kappaB m ħ V₀ E * L')) ↔
        V₀ ^ 2 ≤ 8 * E * (V₀ - E))) ∧
    (E = V₀ → ∀ (ψ : ℝ → ℂ) (r t : ℂ), IsScattering m ħ V₀ L E ψ r t →
      ‖t‖ ^ 2 = (1 + m * V₀ * L ^ 2 / (2 * ħ ^ 2))⁻¹) ∧
    ContinuousAt (fun E' => Tprob m ħ V₀ L E') V₀ ∧
    (V₀ < E →
      (∀ (ψ : ℝ → ℂ) (r t : ℂ), IsScattering m ħ V₀ L E ψ r t →
        ‖t‖ ^ 2 = (1 + V₀ ^ 2 / (4 * E * (E - V₀)) * Real.sin (qB m ħ V₀ E * L) ^ 2)⁻¹) ∧
      (Tprob m ħ V₀ L E = 1 ↔ ∃ n : ℕ, 1 ≤ n ∧ qB m ħ V₀ E * L = n * Real.pi)) ∧
    (∃ (ψ : ℝ → ℂ) (r t : ℂ), IsScattering (1 / 2) 1 10 1 1 ψ r t ∧
      16 * 1 * (10 - 1) / 10 ^ 2 * Real.exp (-2 * kappaB (1 / 2) 1 10 1 * 1) < ‖t‖ ^ 2) := by
  refine ⟨scattering_exists_unique hm hħ hL hE, fun ψ r t h => ?_, fun hEV => ?_,
    fun hEV ψ r t h => ?_, Tprob_continuousAt hm hħ hV L, fun hVE => ?_,
    regime1_counterexample.2.2.2⟩
  · obtain ⟨-, hr, ht, hf, hT, -⟩ := h.amplitudes hm hħ hL hE
    exact ⟨hr, ht, hf, hT, rfl⟩
  · refine ⟨fun ψ r t h => ?_, Tprob_regime1_range hm hħ hV hL hE hEV,
      Tprob_regime1_strictAntiOn hm hħ hV hE hEV, Tprob_regime1_upper hm hħ hV hL hE hEV,
      Tprob_regime1_lower hm hħ hV hL hE hEV, Tprob_regime1_ratio hm hħ hV hE hEV,
      Tprob_regime1_log hm hħ hV hE hEV, Tprob_regime1_le_iff hm hħ hV hE hEV L,
      Tprob_regime1_bound_all_iff hm hħ hV hE hEV⟩
    rw [(h.amplitudes hm hħ hL hE).2.2.2.2.1, Tprob_regime1 hm hħ hE hEV]
  · subst hEV
    rw [(h.amplitudes hm hħ hL hE).2.2.2.2.1, Tprob_regime2 hħ L]
  · exact ⟨fun ψ r t h => by
      rw [(h.amplitudes hm hħ hL hE).2.2.2.2.1, Tprob_regime3 hm hħ hV hVE],
      Tprob_regime3_eq_one_iff hm hħ hV hL hVE⟩

end

end W23Q0070

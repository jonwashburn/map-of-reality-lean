import Mathlib

/-!
# M-0397: the exact solution of the Kitaev honeycomb model, with its Majorana and flux excitations

Self-contained: this file imports Mathlib only. Every definition used is in this file.

## The setting (definitions; nothing is assumed about them)

* The honeycomb lattice on a torus. The unit cells form a finite abelian group `G`, with two shifts
  `dy`, `dz`. Each cell `g` holds an `A` site `(false, g)` and a `B` site `(true, g)`. Bond `(g, 0)`
  (type x) joins `A g` to `B g`, bond `(g, 1)` (type y) joins `A (g + dy)` to `B g`, bond `(g, 2)`
  (type z) joins `A g` to `B (g + dz)`. When `dy`, `dz` and `dy + dz` are nonzero every site has three
  different neighbours and every hexagon has six different corners.
* The spin space `Fock (Site G)`: the complex functions on the configurations of the `2 |G|` spins.
  `sx j`, `sy j`, `sz j` are the Pauli operators of the spin at `j`, and `sigma c j` is their list.
* `spinH dy dz x y z`: Kitaev's Hamiltonian `- Σ_bonds J_a σ^a σ^a`, with real couplings `x`, `y`, `z` on
  the three bond types. `eig U s v` says `U v = s v` for a real number `s`.
* `plaquette dy dz g`: Kitaev's six-spin plaquette operator of the hexagon of cell `g`.
* The Majorana side. `CAR a`: the operators `a i` square to one and anticommute pairwise. A
  four-Majorana system has four such operators on every site; `constraint`, `pauli`, `link`,
  `hamiltonian`, `physical` are Kitaev's `D = b^x b^y b^z c`, `i b^a c`, `i b^a_j b^a_k`, the Hamiltonian
  written with `i b^a c`, and the states with every `D = 1`. `maj` is one concrete such system, on a
  spin bit and a gauge bit per site.
* Gauge sectors. `Gauge G`: a sign on every bond. `hopping dy dz x y z U`: the real `|G| × |G|` matrix
  of the sector `U` (coupling times bond sign). `flux U l`: the product of the signs along a list of
  bonds; `hexagon dy dz g`: the six bonds of a hexagon; `flat G`: the uniform sector.
  `nuclear M`: the sum of the singular values of `M`; `energy dy dz x y z U`: minus that sum for the
  hopping matrix of `U` (the vacuum energy of the sector). `level s r = Σ_i s_i r_i`.
  `resolved dy dz a x y z U E`: `E` is a level of the sector `U` (the Hamiltonian reads `E` on a
  nonzero joint eigenvector of the bond operators with the signs of `U` and total constraint `+1`).
* Mirror tori. `Mirror dy dz m`: a reflection of a torus with `2 m` zigzag rows that fixes the cells
  of two rows and exchanges the x and y bonds (the lattice symmetry of Lieb's flux theorem).
  `mirrorZ4` is the smallest one: four cells, eight spins. `mirrorProd n k` is the torus of `n`
  cells in a row and `2 n k` rows, with the shifts `(1, 0)` and `(0, 1)`.

## What is proved

1. The fluxes of the spin model. Every plaquette operator commutes with `spinH`, on every torus and
   for all couplings (`plaquette_comm_spinH`). When `dy + dz ≠ 0` it is the ordered product of the six
   bond terms of its hexagon (`plaquette_eq_bonds`) and plaquette operators commute with each other
   (`plaquette_comm`); on six different corners each squares to one (`plaquette_sq`).
2. The Majorana representation. The concrete system `maj` obeys the Clifford relations and has the
   dimension of four Majoranas per site (`majCAR`, `majDim`). The spin space embeds onto exactly the
   states with every `D = 1` (`emb_injective`, `maj_physical`); there `i b^a c` is the spin operator
   (`emb_pauli_apply`), the Majorana Hamiltonian is Kitaev's spin Hamiltonian
   (`emb_hamiltonian_apply`), and, when `dy + dz ≠ 0`, the product of the six bond operators around
   a hexagon acts as the six-spin plaquette operator (`emb_flux`). So the two have the same
   energies (`maj_levels`) and the same fluxes (`emb_flux_eig`).
3. The exact solution. For every four-Majorana system obeying the Clifford relations: the bond
   operators square to one, commute with each other and with the Hamiltonian (`linkSq`, `linkComm`,
   `linkIntegral`); on a joint eigenvector of the bond operators the Hamiltonian is the quadratic
   form in the matter Majoranas with the hopping matrix of the sector (`sectorAction`,
   `sectorLevel`); the energies with every `D = 1` are exactly the signed sums of the singular values
   of the hopping matrix of some sector with an occupation pattern of the allowed parity
   (`fullSpectrum`); the lowest level of every sector is its vacuum energy or that plus twice the
   smallest singular value (`sectorFloor`); pairs of Majorana excitations (`excitedPair`); a pair of
   flux excitations on the two hexagons sharing a z bond (`createTwoFlux`). Read on the spin model:
   `spinSpectrum`, `spinLowerBound`, `spinSector`, `spinSectorFloor`, `spinTwoFlux`. A spin
   eigenstate that is a joint eigenvector of the plaquette operators has its energy among the
   levels of a gauge sector with exactly those hexagon fluxes (`sectorFromFlux`, `spinFluxSector`).
4. The uniform sector in momentum space. The plane waves diagonalise the hopping matrix of the
   uniform sector with Kitaev's `f = Jx + Jy e^{i θ2} + Jz e^{i θ1}` (`blochEigen`); its singular
   values are exactly the numbers `|f|` at the lattice momenta (`blochSingular`, `blochNuclear`). In
   every sector every singular value is at least `|z| - |x| - |y|` and the two permuted bounds
   (`gapSingular`). `f` has a zero exactly when the couplings obey the triangle inequalities
   (`triCriterion`), and then suitable tori have levels of the uniform sector as small as one likes
   (`gapless`, `gaplessLevel`).
5. The flux-free ground state (Lieb's flux theorem for this model, proved at the level of the spins
   by reflection positivity). For equal x and y couplings and every real z coupling, on a mirror
   torus with `dy ≠ 0`: the spin Hamiltonian has a least real eigenvalue, attained on a vector with
   real entries (`rpSpinGround`, `spinGround`); reflecting a ground state through the mirror gives
   ground states whose plaquettes carry the signs of one half, their mirror image on the other half
   and `+1` on every plaquette that crosses the mirror (`mirrorStep`); a pattern with a `-1` on a
   crossing plaquette has strictly fewer `+1` than the two reflected patterns on average
   (`stepGain`); so there is a ground state on which every plaquette reads `+1` (`liebFluxFree`).
   Its energy is a level of a gauge sector all of whose hexagon fluxes are `+1` (`groundFluxFree`),
   and when the shifts generate the cells it is the lowest level of that sector: minus the sum of
   the singular values of its hopping matrix, or that plus twice the smallest one (`groundEnergy`).
   Mirror tori exist at every size: the torus of `n` cells in a row and `2 n k` rows is one
   (`mirrorProd`), so both statements hold there for all `n ≥ 2` and `k ≥ 1` (`liebOnTori`,
   `groundOnTori`).

## Hypotheses, as they appear in the statements

* `AddSubgroup.closure {dy, dz} = ⊤`: the two shifts generate the cells (the torus is connected).
* `dy ≠ 0`, `dz ≠ 0`, `dy + dz ≠ 0`, where a statement needs different corners of a hexagon.
* `CAR a` and the dimension of four Majoranas per site, for the statements about an arbitrary
  Majorana system; both hold for `maj`.
* `x = y` and a mirror `M : Mirror dy dz m` with `m ≠ 0`, for the flux-free ground state.
* The triangle inequalities, where a statement is about the gapless phase.

## What is not proved

* The flux-free ground state is proved under Lieb's conditions only: two equal couplings and a
  mirror torus. For three different couplings it is not proved here.
* `liebFluxFree` produces one ground state with every plaquette `+1`. It does not say that the
  ground state is unique or that every ground state has this property.
* It fixes the six-bond fluxes only. The two loops around the torus are not fixed, so the ground
  sector is not identified with the uniform sector `flat G`, and the ground energy is not
  identified with the momentum sum of `blochNuclear`.
* The mirror tori constructed in this file are `mirrorZ4` and the family `mirrorProd n k`. A torus
  of another shape is covered only when a mirror is supplied for it.
* Every statement is for a finite torus. No limit of large tori is taken; the gapless statement
  says that suitable finite tori have levels of the uniform sector below any given positive number.
* Nothing is said about a magnetic field, about the phases beyond the spectrum, or about which
  materials follow this Hamiltonian.
-/

noncomputable section

namespace W45_M0397

section PartCore

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## 1. Real square matrices: square roots, orthogonal matrices, sums of singular values -/

abbrev Sq (ι : Type) := Matrix ι ι ℝ

variable {ι κ : Type}

theorem starT (A : Sq ι) : star A = Aᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem diagPS {A : Sq ι} {D : Sq κ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    0 ≤ fromBlocks A (0 : Matrix ι κ ℝ) 0 D := by
  obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨d, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
  refine ⟨fromBlocks a 0 0 d, ?_⟩
  simp [starT, fromBlocks_transpose, fromBlocks_multiply]

theorem diagSqrt {A : Sq ι} {D : Sq κ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    CFC.sqrt (fromBlocks A (0 : Matrix ι κ ℝ) 0 D) =
    fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D) := by
  apply (CFC.sqrt_eq_iff _ _ (diagPS hA hD)
    (diagPS (CFC.sqrt_nonneg A) (CFC.sqrt_nonneg D))).mpr
  simp [fromBlocks_multiply, CFC.sqrt_mul_sqrt_self A hA, CFC.sqrt_mul_sqrt_self D hD]

theorem intertwine {A : Sq ι} {D : Sq κ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (B : Matrix ι κ ℝ) (h : A * B = B * D) :
    CFC.sqrt A * B = B * CFC.sqrt D := by
  have hm : Commute (fromBlocks A (0 : Matrix ι κ ℝ) 0 D)
      (fromBlocks 0 B 0 0) := by
    simp [Commute, SemiconjBy, fromBlocks_multiply, h]
  have he := (hm.cfcₙ_nnreal NNReal.sqrt).eq
  rw [← CFC.sqrt, diagSqrt hA hD] at he
  simpa [fromBlocks_multiply] using congrArg Matrix.toBlocks₁₂ he

def leftRoot (B : Sq ι) : Sq ι := CFC.sqrt (B * Bᵀ)

omit [DecidableEq ι] in
theorem gramPS (B : Sq ι) : 0 ≤ B * Bᵀ := by
  rw [← starT]
  exact mul_star_self_nonneg _

@[simp] theorem leftRootSq (B : Sq ι) : leftRoot B * leftRoot B = B * Bᵀ :=
  CFC.sqrt_mul_sqrt_self _ (gramPS B)

@[simp] theorem leftRootSym (B : Sq ι) : (leftRoot B)ᵀ = leftRoot B := by
  rw [← starT]
  exact (CFC.sqrt_nonneg _).star_eq

theorem crossPSD (B : Sq ι) :
    (fromBlocks (leftRoot B) (-B) (-Bᵀ) (leftRoot Bᵀ)).PosSemidef := by
  let X : Sq (ι ⊕ ι) := fromBlocks 0 B Bᵀ 0
  have hx : IsSelfAdjoint X := by
    simp [IsSelfAdjoint, starT, X, fromBlocks_transpose]
  have hpos : 0 ≤ CFC.abs X - X := by
    rw [CFC.abs_sub_self X hx, two_nsmul]
    exact add_nonneg (CFC.negPart_nonneg _) (CFC.negPart_nonneg _)
  have hdiag : CFC.abs X = fromBlocks (leftRoot B) 0 0 (leftRoot Bᵀ) := by
    rw [CFC.abs, hx]
    simpa [X, fromBlocks_multiply, leftRoot] using diagSqrt (gramPS B) (gramPS Bᵀ)
  rw [hdiag, sub_eq_add_neg] at hpos
  apply nonneg_iff_posSemidef.mp
  simpa [X, fromBlocks_neg, fromBlocks_add] using hpos

omit [DecidableEq κ] in
theorem crossBound (B : Sq ι) (F G : Matrix ι κ ℝ) :
    2 * (Fᵀ * B * G).trace ≤
      (Fᵀ * leftRoot B * F).trace + (Gᵀ * leftRoot Bᵀ * G).trace := by
  have h := ((crossPSD B).conjTranspose_mul_mul_same (fromRows F G)).trace_nonneg
  have ht : (Gᵀ * Bᵀ * F).trace = (Fᵀ * B * G).trace := by
    rw [← trace_transpose (Gᵀ * Bᵀ * F)]
    simp [Matrix.mul_assoc]
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows] at h
  simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, trace_add, trace_neg, ht] at h
  linarith

def orth (X : Sq ι) : Prop := X * Xᵀ = 1

theorem orthT {X : Sq ι} (hX : orth X) : orth Xᵀ := by
  simpa [orth] using (Matrix.mul_eq_one_comm.mp hX)

theorem orthMul {A B : Sq ι} (ha : orth A) (hb : orth B) : orth (A * B) := by
  unfold orth
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, show B * Bᵀ = 1 from hb,
    Matrix.one_mul]
  exact ha

def mirror (u : ι → ℝ) : Sq ι := 1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u

theorem orthMirror (u : ι → ℝ) : orth (mirror u) := by
  by_cases h : u = 0
  · simp [h, mirror, orth]
  have hn : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp h
  simp only [orth, mirror, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem mirrorApply (u v : ι → ℝ) :
    v ᵥ* mirror u = v - (2 / (u ⬝ᵥ u) * (v ⬝ᵥ u)) • u := by
  rw [mirror, vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, smul_smul]

theorem mirrorMap {u v : ι → ℝ} (h : u ⬝ᵥ u = v ⬝ᵥ v) :
    u ᵥ* mirror (u - v) = v := by
  by_cases he : u = v
  · simp [he, mirror]
  have hn : (u - v) ⬝ᵥ (u - v) ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr he)
  have e : 2 / ((u - v) ⬝ᵥ (u - v)) * (u ⬝ᵥ (u - v)) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hn, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, h, dotProduct_comm v u]
    ring
  rw [mirrorApply, e, one_smul, sub_sub_cancel]

theorem fitRows {A B : Sq ι} (h : A * Aᵀ = B * Bᵀ) (s : Finset ι) :
    ∃ Q : Sq ι, orth Q ∧ ∀ i ∈ s, (A * Q) i = B i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [orth],by simp⟩
  | @insert j s _ ih =>
    obtain ⟨Q,hq,he⟩ := ih
    let V := A * Q
    have gram : V * Vᵀ = B * Bᵀ := by
      rw [show V = A * Q from rfl, transpose_mul, Matrix.mul_assoc A,
        ← Matrix.mul_assoc Q, show Q * Qᵀ = 1 from hq, Matrix.one_mul, h]
    have g (i k) : V i ⬝ᵥ V k = B i ⬝ᵥ B k :=
      congrArg (fun M : Sq ι => M i k) gram
    refine ⟨Q * mirror (V j - B j),orthMul hq (orthMirror _),?_⟩
    intro i hi
    rw [← Matrix.mul_assoc]
    change V i ᵥ* mirror (V j - B j) = B i
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact mirrorMap (g _ _)
    · have hv : V i = B i := he i hi
      have hh : V i ⬝ᵥ (V j - B j) = 0 := by rw [dotProduct_sub,g,hv,sub_self]
      rw [mirrorApply, hh, mul_zero, zero_smul, sub_zero, hv]

theorem polarComplete (A : Sq ι) : ∃ Q : Sq ι, orth Q ∧ leftRoot A * Q = A := by
  have h : leftRoot A * (leftRoot A)ᵀ = A * Aᵀ := by rw [leftRootSym, leftRootSq]
  obtain ⟨Q,hq,he⟩ := fitRows h Finset.univ
  exact ⟨Q,hq, Matrix.ext fun i j => congrFun (he i (Finset.mem_univ i)) j⟩

def nuclear (A : Sq ι) := (leftRoot A).trace

theorem nuclearAttained (A : Sq ι) : ∃ Q : Sq ι, orth Q ∧ (Aᵀ * Q).trace = nuclear A := by
  obtain ⟨Q,hq,he⟩ := polarComplete A
  refine ⟨Q,hq,?_⟩
  have h : Aᵀ = Qᵀ * leftRoot A := by rw [← leftRootSym A, ← transpose_mul, he]
  rw [h, trace_mul_cycle, show Q * Qᵀ = 1 from hq, Matrix.one_mul]
  rfl

theorem nuclearBound (A : Sq ι) {X : Sq ι} (hx : orth X) :
    (Aᵀ * X).trace ≤ nuclear A := by
  obtain ⟨Q,hq,he⟩ := polarComplete A
  have h : Aᵀ = Qᵀ * leftRoot A := by rw [← leftRootSym A, ← transpose_mul, he]
  have hp : (leftRoot A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have ht := (hp.conjTranspose_mul_mul_same (Q-X)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    trace_mul_cycle Qᵀ, show Q * Qᵀ = 1 from hq, Matrix.one_mul,
    trace_mul_cycle Xᵀ (leftRoot A) X, show X * Xᵀ = 1 from hx, Matrix.one_mul,
    ← h, Matrix.mul_assoc Xᵀ, he, ← trace_transpose (Xᵀ * A), transpose_mul,
    transpose_transpose] at ht
  unfold nuclear
  linarith

theorem singularFactor (A : Sq ι) : ∃ (L R : Sq ι) (s : ι → ℝ), orth L ∧ orth R ∧
    (∀ i, 0 ≤ s i) ∧ L * diagonal s * Rᵀ = A ∧ nuclear A = ∑ i, s i := by
  obtain ⟨Q,hq,he⟩ := polarComplete A
  have hp : (leftRoot A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let U := hp.1.eigenvectorUnitary
  let L := (U : Sq ι)
  have hl : orth L := by
    rw [orth, ← starT]
    exact U.property.2
  refine ⟨L, Qᵀ * L, hp.1.eigenvalues,hl,orthMul (orthT hq) hl,hp.eigenvalues_nonneg,?_,?_⟩
  · have h := hp.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, starT] at h
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
    exact congrArg (fun M : Sq ι => M * Q) h.symm |>.trans he
  · exact hp.1.trace_eq_sum_eigenvalues

def signVec (A : ι → ℝ) := ∀ i, A i * A i = 1

def weighted (f : ι → ι) (v : ι → ℝ) : Sq ι :=
  Matrix.of fun i j => if f j = i then v j else 0

/-! ## 2. Operators on a complex space: anticommutation and eigenvectors -/

section Spin

variable {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev Op (V : Type) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V

def anti (A B : Op V) := A * B = -(B * A)

def CAR (a : ι → Op V) : Prop := (∀ i, a i * a i = 1) ∧ ∀ i j, i ≠ j → anti (a i) (a j)

theorem anti.symm {A B : Op V} (h : anti A B) : anti B A := by
  unfold anti at *
  rw [h, neg_neg]

theorem anti.two {A B C : Op V} (h : anti A B) (k : anti A C) : Commute A (B*C) := by
  unfold anti at *
  rw [Commute, SemiconjBy, ← mul_assoc, h, neg_mul, mul_assoc, k, mul_neg, neg_neg, mul_assoc]

theorem anti.skip {A B C : Op V} (h : Commute A B) (k : anti A C) : anti A (B*C) := by
  rw [anti, ← mul_assoc, h.eq, mul_assoc, show A*C = -(C*A) from k, mul_neg, mul_assoc]

theorem anti.pass {A B C : Op V} (h : anti A B) (k : Commute A C) : anti A (B*C) := by
  rw [anti, ← mul_assoc, show A*B = -(B*A) from h, neg_mul, mul_assoc, k.eq, mul_assoc]

def pairOp (A B : Op V) : Op V := Complex.I • (A * B)

theorem pairSquare {A B : Op V} (ha : A*A=1) (hb : B*B=1) (h : anti A B) :
    pairOp A B * pairOp A B = 1 := by
  unfold pairOp
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, mul_assoc,
      ← mul_assoc B, show B*A = -(A*B) from h.symm, neg_mul, mul_neg, ← mul_assoc A,
      ← mul_assoc, ha, one_mul, hb, neg_smul, one_smul, neg_neg]

theorem pairComm {A B C D : Op V} (h : anti A C) (k : anti A D) (u : anti B C)
    (v : anti B D) : Commute (pairOp A B) (pairOp C D) := by
  exact (((h.two k).mul_left (u.two v)).smul_left _).smul_right _

theorem pairAnti {A B : Op V} (h : anti A B) : anti A (pairOp A B) := by
  unfold pairOp anti
  rw [mul_smul_comm, smul_mul_assoc, show A*(A*B) = -((A*B)*A) from
      anti.skip (Commute.refl A) h, smul_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem carPair {a : Bool × ι → Op V} (ha : CAR a) (i j : ι) (h : i ≠ j) :
    Commute (pairOp (a (false,i)) (a (true,i))) (pairOp (a (false,j)) (a (true,j))) :=
  pairComm (ha.2 _ _ (by simp [h])) (ha.2 _ _ (by simp)) (ha.2 _ _ (by simp))
    (ha.2 _ _ (by simp [h]))

/-- `- Σ_e c_e A_e B_e`: a sum of bond terms with real weights, for operators on any complex space. -/
def bondHam (c : κ → ℝ) (A B : κ → Op V) : Op V := ∑ e, (c e : ℂ) • -(A e * B e)

omit [DecidableEq κ] in
theorem bondHam_apply (c : κ → ℝ) (A B : κ → Op V) (v : V) :
    bondHam c A B v = ∑ e, (c e : ℂ) • -(A e (B e v)) := by
  simp only [bondHam, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    Module.End.mul_apply]

omit [DecidableEq κ] in
theorem bondHam_comm {c : κ → ℝ} {A B : κ → Op V} {T : Op V} (h : ∀ e, Commute T (A e * B e)) :
    Commute T (bondHam c A B) := by
  unfold bondHam
  exact Commute.sum_right _ _ _ fun e _ => ((h e).neg_right).smul_right _

def phase (s : Bool) : ℝ := if s then -1 else 1

@[simp] theorem phaseSq (s : Bool) : phase s * phase s = 1 := by cases s <;> simp [phase]
@[simp] theorem phaseNot (s : Bool) : phase (!s) = -phase s := by cases s <;> simp [phase]

def eig (U : Op V) (s : ℝ) (v : V) : Prop := U v = s • v

theorem eig.zero (U : Op V) (s : ℝ) : eig U s (0 : V) := by simp [eig]

theorem eig.add {U : Op V} {s : ℝ} {v w : V} (h : eig U s v) (k : eig U s w) :
    eig U s (v+w) := by rw [eig,map_add,show U v = _ from h,show U w = _ from k,smul_add]

theorem eig.move {U T : Op V} {s : ℝ} {v : V} (h : eig U s v) (hc : Commute U T) :
    eig U s (T v) := by
  change (U*T) v = _
  rw [hc.eq, Module.End.mul_apply, show U v = _ from h]
  exact map_smul (T.restrictScalars ℝ) s v

theorem eig.reverse {U T : Op V} {s : ℝ} {v : V} (h : eig U s v) (hc : anti U T) :
    eig U (-s) (T v) := by
  change (U*T) v = _
  rw [show U*T = -(T*U) from hc, LinearMap.neg_apply, Module.End.mul_apply,
    show U v = _ from h, neg_smul]
  exact congrArg Neg.neg (map_smul (T.restrictScalars ℝ) s v)

theorem eig.unique {U : Op V} {s t : ℝ} {v : V} (h : eig U s v) (k : eig U t v)
    (hv : v ≠ 0) : s = t := by
  exact smul_left_injective ℝ hv ((show U v = _ from h).symm.trans k)

end Spin

/-! ## 3. The spin-1/2 space of a finite set of sites and its Pauli operators

`Fock ι` is the space of complex functions on spin configurations `ι → Bool` (`false` is spin up,
`true` is spin down). `sx j` flips spin `j`, `sz j` multiplies by `+1` (up) or `-1` (down), and
`sy j = i sx j sz j`; in the basis of configurations these are the three Pauli matrices at site `j`
tensored with the identity elsewhere. -/

section Pauli

abbrev Fock (ι : Type) := (ι → Bool) → ℂ

def bitFlip (j : ι) (v : ι → Bool) (i : ι) := if i=j then !(v i) else v i

omit [Fintype ι] in
@[simp] theorem bitRepeat (i : ι) (v : ι → Bool) : bitFlip i (bitFlip i v) = v := by
  funext j
  by_cases h : j=i <;> simp [bitFlip,h]

omit [Fintype ι] in
theorem bitSwap (i j : ι) (v : ι → Bool) :
    bitFlip i (bitFlip j v) = bitFlip j (bitFlip i v) := by
  funext k
  unfold bitFlip
  split_ifs <;> rfl

def sx (j : ι) : Op (Fock ι) where
  toFun f v := f (bitFlip j v)
  map_add' f g := by ext1 v; rfl
  map_smul' t f := by ext1 v; rfl

omit [Fintype ι] [DecidableEq ι] in
def sz (j : ι) : Op (Fock ι) where
  toFun f v := (phase (v j) : ℂ) * f v
  map_add' f g := by ext1 v; simp [mul_add]
  map_smul' t f := by ext1 v; simp [mul_left_comm]

def sy (j : ι) : Op (Fock ι) := pairOp (sx j) (sz j)

def sigma (c : Fin 3) (j : ι) : Op (Fock ι) := if c = 0 then sx j else if c = 1 then sy j else sz j

omit [Fintype ι] in
theorem sx_sq (j : ι) : sx j * sx j = 1 := by
  refine LinearMap.ext fun f => funext fun v => ?_
  change f (bitFlip j (bitFlip j v)) = f v
  rw [bitRepeat]

omit [Fintype ι] [DecidableEq ι] in
theorem sz_sq (j : ι) : sz j * sz j = 1 := by
  refine LinearMap.ext fun f => funext fun v => ?_
  change (phase (v j) : ℂ) * ((phase (v j) : ℂ) * f v) = f v
  rw [← mul_assoc, ← Complex.ofReal_mul, phaseSq, Complex.ofReal_one, one_mul]

omit [Fintype ι] in
theorem sx_sz_anti (j : ι) : anti (sx j) (sz j) := by
  refine LinearMap.ext fun f => funext fun v => ?_
  change (phase (bitFlip j v j) : ℂ) * f (bitFlip j v) = -((phase (v j) : ℂ) * f (bitFlip j v))
  simp [bitFlip]

omit [Fintype ι] in
theorem sx_comm (i j : ι) : Commute (sx i) (sx j) := by
  refine LinearMap.ext fun f => funext fun v => ?_
  change f (bitFlip j (bitFlip i v)) = f (bitFlip i (bitFlip j v))
  rw [bitSwap]

omit [Fintype ι] [DecidableEq ι] in
theorem sz_comm (i j : ι) : Commute (sz i) (sz j) := by
  refine LinearMap.ext fun f => funext fun v => ?_
  change (phase (v i) : ℂ) * ((phase (v j) : ℂ) * f v) = (phase (v j) : ℂ) * ((phase (v i) : ℂ) * f v)
  ring

omit [Fintype ι] in
theorem sx_sz_comm {i j : ι} (h : i ≠ j) : Commute (sx i) (sz j) := by
  refine LinearMap.ext fun f => funext fun v => ?_
  change (phase (bitFlip i v j) : ℂ) * f (bitFlip i v) = (phase (v j) : ℂ) * f (bitFlip i v)
  simp [bitFlip, Ne.symm h]

end Pauli

/-! ## 4. The honeycomb lattice on a torus and Kitaev's spin Hamiltonian

Unit cells form a finite abelian group `G` (the torus). Each cell `g` holds an `A` site `(false, g)`
and a `B` site `(true, g)`. Bond `(g, 0)` (type x) joins `A g` to `B g`; bond `(g, 1)` (type y) joins
`A (g + dy)` to `B g`; bond `(g, 2)` (type z) joins `A g` to `B (g + dz)`. Every site meets exactly
one bond of each type. -/

section Lattice

variable {G : Type} [AddCommGroup G]

abbrev Site (ι : Type) := Bool × ι
abbrev Bond (ι : Type) := ι × Fin 3

def endA (dy : G) (c : Fin 4) : Equiv.Perm G :=
  if c = 2 then Equiv.addRight dy else Equiv.refl G

def endB (dz : G) (c : Fin 4) : Equiv.Perm G :=
  if c = 3 then Equiv.addRight dz else Equiv.refl G

def locA (dy : G) (e : Bond G) : Site G := (false, endA dy e.2.succ e.1)
def locB (dz : G) (e : Bond G) : Site G := (true, endB dz e.2.succ e.1)

def couplings (x y z : ℝ) (k : Fin 3) : ℝ := if k = 0 then x else if k = 1 then y else z

/-- Kitaev's Hamiltonian `- Σ_bonds J_a σ^a σ^a` on the spin-1/2 space of the `2 |G|` sites. -/
def spinH [Fintype G] [DecidableEq G] (dy dz : G) (x y z : ℝ) : Op (Fock (Site G)) :=
  bondHam (fun e : Bond G => couplings x y z e.2) (fun e => sigma e.2 (locA dy e))
    (fun e => sigma e.2 (locB dz e))

theorem spinH_apply [Fintype G] [DecidableEq G] (dy dz : G) (x y z : ℝ) (f : Fock (Site G)) :
    spinH dy dz x y z f =
      ∑ e : Bond G, (couplings x y z e.2 : ℂ) •
        -(sigma e.2 (locA dy e) (sigma e.2 (locB dz e) f)) :=
  bondHam_apply (fun e : Bond G => couplings x y z e.2) (fun e => sigma e.2 (locA dy e))
    (fun e => sigma e.2 (locB dz e)) f

/-- The six bonds around the hexagon of cell `g`, in order, with types y, z, x, y, z, x. Its corners
in order are `B g, A (g+dy), B (g+dy+dz), A (g+dy+dz), B (g+dz), A g`. -/
def hexagon (dy dz g : G) : List (Bond G) :=
  [(g, 1), (g + dy, 2), (g + dy + dz, 0), (g + dz, 1), (g, 2), (g, 0)]

/-- Kitaev's plaquette operator: at each corner of the hexagon the Pauli operator of the bond type
that leaves the hexagon there. -/
def plaquette [DecidableEq G] (dy dz g : G) : Op (Fock (Site G)) :=
  sz (true, g) * sx (false, g + dy) * sy (true, g + dy + dz) * sz (false, g + dy + dz) *
    sx (true, g + dz) * sy (false, g)

/-- A sign on every bond (a gauge sector of the Majorana solution). -/
def Gauge (G : Type) := {u : Bond G → ℝ // ∀ e, u e * u e = 1}

def value (U : Gauge G) (e : Bond G) : ℝ := U.val e

omit [AddCommGroup G] in
theorem valueSign (U : Gauge G) (e : Bond G) : value U e * value U e = 1 := U.property e

theorem flatSign (G : Type) (e : Bond G) :
    Function.const (Bond G) (1 : ℝ) e * Function.const (Bond G) (1 : ℝ) e = 1 := one_mul 1

def flat (G : Type) : Gauge G := ⟨Function.const (Bond G) 1, flatSign G⟩

/-- The hopping matrix of a gauge sector: entry `(A-cell, B-cell)` is coupling times bond sign. -/
def hopping [DecidableEq G] (dy dz : G) (x y z : ℝ) (U : Gauge G) : Sq G :=
  x • weighted id (fun g => value U (g, 0)) +
  y • weighted (fun g => g + dy) (fun g => value U (g, 1)) +
  z • (weighted (fun g => g + dz) (fun g => value U (g, 2)))ᵀ

def flux (U : Gauge G) (l : List (Bond G)) : ℝ := (l.map (value U)).prod

end Lattice

end PartCore

section PartSys

open Matrix

/-! ## 5. Majorana systems: four operators per site, constraints, spins, links -/

section Sys

variable {ι : Type} {V : Type} [AddCommGroup V] [Module ℂ V]

def joint (U : ι → Op V) (s : ι → ℝ) (v : V) := ∀ i, eig (U i) (s i) v

def parity [Fintype ι] (s : ι → Bool) : ℝ := ∏ i, phase (s i)

def pairs (a : Bool × ι → Op V) (i : ι) := pairOp (a (false,i)) (a (true,i))

abbrev Orb (ι : Type) := ι × Fin 4
abbrev System (ι V : Type) [AddCommGroup V] [Module ℂ V] := Bool × Orb ι → Op V

def localOp (a : System ι V) (v : Site ι) (c : Fin 4) := @id (Op V) (a (v.1,v.2,c))

def constraint (a : System ι V) (v : Site ι) :=
  localOp a v 1 * localOp a v 2 * (localOp a v 3 * localOp a v 0)

def pauli (a : System ι V) (v : Site ι) (c : Fin 4) :=
  pairOp (localOp a v c) (localOp a v 0)

def physical (a : System ι V) (w : V) := ∀ v, eig (constraint a v) 1 w

def word (U : ι → Op V) (l : List ι) := (l.map U).prod

def total [Fintype ι] (a : System ι V) := word (constraint a) Finset.univ.toList

end Sys

section SysLattice

variable {G : Type} [AddCommGroup G] {V : Type} [AddCommGroup V] [Module ℂ V]

def link (dy dz : G) (a : System G V) (e : Bond G) :=
  pairOp (localOp a (locA dy e) e.2.succ) (localOp a (locB dz e) e.2.succ)

def isOn (dy dz : G) (e : Bond G) (v : Site G) := locA dy e = v ∨ locB dz e = v

def spinTerm (dy dz : G) (a : System G V) (e : Bond G) :=
  -(pauli a (locA dy e) e.2.succ * pauli a (locB dz e) e.2.succ)

def hamiltonian [Fintype G] (dy dz : G) (a : System G V) (x y z : ℝ) :=
  ∑ e, couplings x y z e.2 • spinTerm dy dz a e

end SysLattice

end PartSys

section PartA

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## 6. The exact Majorana solution on a general torus

Cells form a finite abelian group `G` with shifts `dy dz` (bond `(g, 0)` joins `A g` to `B g`, bond
`(g, 1)` joins `A (g + dy)` to `B g`, bond `(g, 2)` joins `A g` to `B (g + dz)`). For any four-Majorana
system `a` obeying the Clifford relations: bond operators commute with the Hamiltonian and with each
other; on a joint eigenspace of the bond operators the Hamiltonian is a quadratic form in the matter
Majoranas with the hopping matrix of the sector; every constrained (`D = 1`) energy level is a
parity-allowed signed sum of singular values of some sector, and conversely. -/

section MajoranaSolution

variable {ι κ : Type}
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

section Joint

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem opReal (T : Op V) (s : ℝ) (v : V) : T (s • v) = s • T v :=
  map_smul (T.restrictScalars ℝ) s v

theorem eig.scale {U : Op V} {s : ℝ} {v : V} (h : eig U s v) (t : ℝ) :
    eig U s (t • v) := by
  rw [eig,opReal,show U v = _ from h,smul_comm]

theorem squareApply {U : Op V} (h : U * U = 1) (v : V) : U (U v) = v := by
  rw [← Module.End.mul_apply,h,Module.End.one_apply]

theorem squareNe {U : Op V} (h : U * U = 1) {v : V} (hv : v ≠ 0) : U v ≠ 0 := by
  intro e
  exact hv (by rw [← squareApply h v,e,map_zero])

theorem splitEig {U : Op V} (h : U * U = 1) {v : V} (hv : v ≠ 0) :
    ∃ b, (v + phase b • U v) ≠ 0 ∧ eig U (phase b) (v + phase b • U v) := by
  have s (b) : eig U (phase b) (v + phase b • U v) := by
    rw [eig,map_add,opReal,squareApply h,smul_add,smul_smul,phaseSq,one_smul,add_comm]
  by_cases e : v + U v = 0
  · refine ⟨true,?_,s _⟩
    have g : U v = -v := eq_neg_of_add_eq_zero_right e
    simp only [g,phase,if_true,neg_smul,one_smul,neg_neg]
    rw [← two_smul ℝ v]
    exact smul_ne_zero (by norm_num) hv
  exact ⟨false,by simpa [phase] using e,s _⟩


omit [DecidableEq ι] in
theorem jointSelect (U : ι → Op V) (hs : ∀ i, U i * U i = 1)
    (hc : ∀ i j, Commute (U i) (U j)) (P : V → Prop)
    (stable : ∀ i b v, P v → P (v + phase b • U i v))
    {v : V} (hv : v ≠ 0) (hp : P v) :
    ∃ (s : ι → Bool) (w : V), w ≠ 0 ∧ P w ∧ joint U (phase ∘ s) w := by
  classical
  have go (t : Finset ι) : ∃ (s : ι → Bool) (w : V), w ≠ 0 ∧ P w ∧
      ∀ i ∈ t, eig (U i) (phase (s i)) w := by
    induction t using Finset.induction_on with
    | empty => exact ⟨Function.const ι false,v,hv,hp,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨s,w,hw,hpw,he⟩ := ih
      obtain ⟨b,hb,heb⟩ := splitEig (hs i) hw
      refine ⟨Function.update s i b,_,hb,stable i b w hpw,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]
        exact heb
      · rw [Function.update_of_ne (show j ≠ i from by rintro rfl; contradiction)]
        exact (he j hj).add (((he j hj).move (hc j i)).scale _)
  obtain ⟨s,w,hw,hpw,he⟩ := go Finset.univ
  exact ⟨s,w,hw,hpw,fun i => he i (Finset.mem_univ _)⟩


omit [DecidableEq ι] in
@[simp] theorem paritySq (s : ι → Bool) : parity s * parity s = 1 := by
  simp [parity, ← Finset.prod_mul_distrib]

theorem parityFlip (s : ι → Bool) (i : ι) :
    parity (bitFlip i s) = -parity s := by
  have h (j : ι) : phase (bitFlip i s j) = (if i=j then (-1:ℝ) else 1) * phase (s j) := by
    by_cases e : i=j
    · subst j
      simp [bitFlip]
    simp [bitFlip,e,Ne.symm e]
  simp only [parity,h,Finset.prod_mul_distrib,Fintype.prod_ite_eq,neg_one_mul]

end Joint

section Enumeration

variable {V : Type} [AddCommGroup V] [Module ℂ V]


omit [DecidableEq ι] [Fintype ι] in
theorem pairCommutes {a : Bool × ι → Op V} (ha : CAR a) (i j : ι) :
    Commute (pairs a i) (pairs a j) := by
  by_cases e : i=j
  · rw [e]
  exact carPair ha i j e

omit [DecidableEq ι] [Fintype ι] in
theorem pairsSq {a : Bool × ι → Op V} (ha : CAR a) (i : ι) : pairs a i * pairs a i = 1 :=
  pairSquare (ha.1 _) (ha.1 _) (ha.2 _ _ (by simp))

omit [DecidableEq ι] [Fintype ι] in
theorem evenComm {a : Bool × ι → Op V} {T : Op V} (ht : ∀ i, anti T (a i)) (i : ι) :
    Commute T (pairs a i) := ((ht _).two (ht _)).smul_right _

omit [Fintype ι] in
theorem pairFlip {a : Bool × ι → Op V} (ha : CAR a) {s : ι → Bool} {v : V}
    (he : joint (pairs a) (phase ∘ s) v) (i : ι) :
    joint (pairs a) (phase ∘ bitFlip i s) (a (false,i) v) := by
  intro j
  by_cases e : j=i
  · subst j
    simp only [Function.comp_apply,bitFlip,if_true,phaseNot]
    exact (he i).reverse (pairAnti (ha.2 _ _ (by simp))).symm
  simp only [Function.comp_apply,bitFlip,if_neg e]
  exact (he j).move (((ha.2 (false,i) (false,j) (by simp [Ne.symm e])).two
      (ha.2 (false,i) (true,j) (by simp))).smul_right _).symm

theorem occupationStates [Nontrivial V] {a : Bool × ι → Op V} (ha : CAR a)
    {T : Op V} (hs : T*T=1) (ht : ∀ i, anti T (a i)) :
    ∃ p : ℝ, p*p=1 ∧ ∀ t : ι → Bool, ∃ w : V, w ≠ 0 ∧
      joint (pairs a) (phase ∘ t) w ∧ eig T (p * parity t) w := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨b,hw,he⟩ := splitEig hs hv
  obtain ⟨s,w,h,hT,hE⟩ := jointSelect _ (pairsSq ha) (pairCommutes ha) (eig T (phase b))
    (fun i _ _ e => e.add ((e.move (evenComm ht i)).scale _)) hw he
  let p := phase b * parity s
  refine ⟨p,by unfold p; rw [mul_mul_mul_comm, phaseSq, paritySq, one_mul], ?_⟩
  intro t
  have go (F : Finset ι) : ∃ (u : ι → Bool) (x : V), x ≠ 0 ∧
      joint (pairs a) (phase ∘ u) x ∧ eig T (p * parity u) x ∧ ∀ i ∈ F, u i = t i := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨s,w,h,hE,?_,by simp⟩
      rw [show p * parity s = phase b by unfold p; rw [mul_assoc, paritySq,mul_one]]
      exact hT
    | @insert i F hi ih =>
      obtain ⟨u,x,hx,hU,hP,hu⟩ := ih
      by_cases e : u i=t i
      · exact ⟨u,x,hx,hU,hP, fun j hj => (Finset.mem_insert.mp hj).elim
            (fun g => by rw [g,e]) (hu j)⟩
      refine ⟨bitFlip i u,a (false,i) x,squareNe (ha.1 _) hx,pairFlip ha hU i,?_,?_⟩
      · rw [parityFlip,mul_neg]
        exact hP.reverse (ht _)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp only [bitFlip,if_true]
        cases g : u j <;> cases k : t j <;> simp_all
      · simp [bitFlip,show j ≠ i from by rintro rfl; contradiction,hu j hj]
  obtain ⟨u,x,hx,hU,hP,hu⟩ := go Finset.univ
  have eq : u=t := funext fun j => hu j (Finset.mem_univ _)
  exact ⟨x,hx,eq ▸ hU,eq ▸ hP⟩

end Enumeration

section BasisParity

variable {V : Type} [AddCommGroup V] [Module ℂ V]

omit [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem jointLI (U : ι → Op V) (s : κ → ι → ℝ) (v : κ → V)
    (hi : Function.Injective s) (hv : ∀ i, v i ≠ 0) (he : ∀ i, joint U (s i) (v i)) :
    LinearIndependent ℂ v := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c e i
  have go (F : Finset κ) : ∃ T : Op V, T (v i) ≠ 0 ∧ ∀ j ∈ F, j ≠ i → T (v j) = 0 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,hv i,by simp⟩
    | @insert j F _ ih =>
      obtain ⟨T,ht,hF⟩ := ih
      by_cases h : j=i
      · subst j
        exact ⟨T,ht,fun k hk hki => hF k ((Finset.mem_insert.mp hk).resolve_left hki) hki⟩
      obtain ⟨a,ha⟩ := Function.ne_iff.mp (hi.ne (Ne.symm h))
      let L := T * (U a - s j a • (1 : Op V))
      have hL (k) : L (v k) = (s k a - s j a) • T (v k) := by
        rw [show L = T * _ from rfl,Module.End.mul_apply,LinearMap.sub_apply,
          LinearMap.smul_apply,Module.End.one_apply,show U a (v k) = _ from he k a,
          ← sub_smul,opReal]
      refine ⟨L,by rw [hL]; exact smul_ne_zero (sub_ne_zero.mpr ha) ht,?_⟩
      intro k hk hki
      rw [hL]
      rcases Finset.mem_insert.mp hk with hkj|hk
      · rw [hkj,sub_self,zero_smul]
      · rw [hF k hk hki,smul_zero]
  obtain ⟨T,ht,hF⟩ := go Finset.univ
  have g := congrArg T e
  rw [map_sum,map_zero,Finset.sum_eq_single i] at g
  · rw [map_smul] at g
    exact (smul_eq_zero.mp g).resolve_right ht
  · intro j hj h
    rw [map_smul,hF j hj h,smul_zero]
  · simp

theorem phaseInjective : Function.Injective phase := by
  intro p q h
  cases p <;> cases q <;> norm_num [phase] at *

omit [DecidableEq ι] in
theorem parityConst : parity (Function.const ι false) = 1 := by
  simp [parity, phase]

theorem parityRule {V : Type} [AddCommGroup V] [Module ℂ V] {a : Bool × ι → Op V} (ha : CAR a)
    (hd : Module.finrank ℂ V = Fintype.card (ι → Bool))
    {T : Op V} (hs : T*T=1) (ht : ∀ i, anti T (a i)) :
    ∃ p : ℝ, p*p=1 ∧ ∀ (t : ι → Bool) (r : ℝ),
      (∃ v, v ≠ 0 ∧ joint (pairs a) (phase ∘ t) v ∧ eig T r v) ↔ p * parity t = r := by
  have hpos : 0 < Module.finrank ℂ V := by
    rw [hd]
    exact Fintype.card_pos
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_pos hpos
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨p,hp,h⟩ := occupationStates ha hs ht
  refine ⟨p,hp,fun t r => ⟨?_,fun e => e ▸ h t⟩⟩
  rintro ⟨w,hw,he,hT⟩
  by_contra ne
  choose v hv hj hg using h
  let m := fun x : Option (ι → Bool) => x.getD t
  let s := fun x : Option (ι → Bool) => fun j : Option ι =>
    j.elim (x.elim r (fun u => p * parity u)) (fun i => phase (m x i))
  have hi : Function.Injective s := by
    intro x y e
    have g : m x = m y := funext fun i => phaseInjective (congrFun e (some i))
    have z := congrFun e none
    cases x <;> cases y <;> simp only [m, Option.getD_some, Option.getD_none] at g
    · rfl
    · subst_vars
      exact (ne z.symm).elim
    · subst_vars
      exact (ne z).elim
    · exact congrArg some g
  have l := jointLI (fun j : Option ι => j.elim T (pairs a)) s
    (fun x => x.elim w v) hi (by rintro (_|u); exact hw; exact hv u)
    (by rintro (_|u) (_|i); exact hT; exact he i; exact hg u; exact hj u i)
  have g := l.fintype_card_le_finrank
  rw [Fintype.card_option, hd] at g
  omega

end BasisParity

section Sites

variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {a : System ι V}

omit [Fintype ι] [DecidableEq ι] in
theorem localCAR (ha : CAR a) (v : Site ι) : CAR (localOp a v) :=
  ⟨fun _ => ha.1 _,fun i j h => ha.2 _ _ (by simp [h])⟩

omit [Fintype ι] [DecidableEq ι] in
theorem separate (ha : CAR a) {v w : Site ι} (h : v ≠ w) (i j : Fin 4) :
    anti (localOp a v i) (localOp a w j) := by
  apply ha.2
  intro e
  exact h (congrArg (fun x : Bool × Orb ι => (x.1,x.2.1)) e)

theorem bivector {A B : Op V} (ha : A*A=1) (hb : B*B=1) (h : anti A B) :
    A * B * (A * B) = -1 := by
  rw [mul_assoc, ← mul_assoc B, show B*A = -(A*B) from h.symm, neg_mul, mul_neg,
    ← mul_assoc A, ← mul_assoc,ha,one_mul,hb]

omit [Fintype ι] [DecidableEq ι] in
theorem constraintSq (ha : CAR a) (v : Site ι) : constraint a v * constraint a v = 1 := by
  let g := localOp a v
  have h := localCAR ha v
  have comm : Commute (g 1 * g 2) (g 3 * g 0) :=
    ((h.2 _ _ (by decide)).two (h.2 _ _ (by decide))).mul_left
      ((h.2 _ _ (by decide)).two (h.2 _ _ (by decide)))
  rw [constraint, comm.symm.mul_mul_mul_comm, bivector (h.1 1) (h.1 2) (h.2 _ _ (by decide)),
    bivector (h.1 3) (h.1 0) (h.2 _ _ (by decide)), neg_mul_neg, one_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem localOdd (ha : CAR a) (v : Site ι) (i : Fin 4) :
    anti (constraint a v) (localOp a v i) := by
  have h := (localCAR ha v).2
  apply anti.symm
  fin_cases i
  · exact anti.skip ((h 0 1 (by decide)).two (h 0 2 (by decide)))
      (anti.pass (h 0 3 (by decide)) (Commute.refl _))
  · exact anti.pass (anti.skip (Commute.refl _) (h 1 2 (by decide)))
      ((h 1 3 (by decide)).two (h 1 0 (by decide)))
  · exact anti.pass (anti.pass (h 2 1 (by decide)) (Commute.refl _))
      ((h 2 3 (by decide)).two (h 2 0 (by decide)))
  · exact anti.skip ((h 3 1 (by decide)).two (h 3 2 (by decide)))
      (anti.skip (Commute.refl _) (h 3 0 (by decide)))

omit [Fintype ι] [DecidableEq ι] in
theorem distantEven (ha : CAR a) {v w : Site ι} (h : v ≠ w) (i : Fin 4) :
    Commute (constraint a v) (localOp a w i) :=
  (((separate ha h.symm i 1).two (separate ha h.symm i 2)).mul_right
    ((separate ha h.symm i 3).two (separate ha h.symm i 0))).symm

omit [Fintype ι] [DecidableEq ι] in
theorem constraintsComm (ha : CAR a) (v w : Site ι) :
    Commute (constraint a v) (constraint a w) := by
  by_cases h : v=w
  · rw [h]
  exact ((distantEven ha h 1).mul_right (distantEven ha h 2)).mul_right
    ((distantEven ha h 3).mul_right (distantEven ha h 0))

omit [Fintype ι] [DecidableEq ι] in
theorem pauliPhysical (ha : CAR a) (v w : Site ι) (c : Fin 4) :
    Commute (constraint a v) (pauli a w c) := by
  by_cases h : v=w
  · subst w
    exact ((localOdd ha v c).two (localOdd ha v 0)).smul_right _
  exact ((distantEven ha h c).mul_right (distantEven ha h 0)).smul_right _

omit [Fintype ι] [DecidableEq ι] in
theorem pauliDifferent (ha : CAR a) {v w : Site ι} (h : v ≠ w) (c d : Fin 4) :
    Commute (pauli a v c) (pauli a w d) :=
  pairComm (separate ha h _ _) (separate ha h _ _) (separate ha h _ _) (separate ha h _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem pauliSq (ha : CAR a) (v : Site ι) {c : Fin 4} (h : c ≠ 0) :
    pauli a v c * pauli a v c = 1 :=
  pairSquare (ha.1 _) (ha.1 _) ((localCAR ha v).2 _ _ h)

omit [Fintype ι] [DecidableEq ι] in
theorem pauliXY (ha : CAR a) (v : Site ι) :
    pauli a v 1 * pauli a v 2 = Complex.I • (constraint a v * pauli a v 3) := by
  have h := localCAR ha v
  unfold pauli pairOp constraint
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
    mul_smul_comm, smul_smul, Complex.I_mul_I, mul_assoc _ (localOp a v 3 * _),
    bivector (h.1 3) (h.1 0) (h.2 _ _ (by decide)), mul_neg_one,
    mul_assoc, ← mul_assoc (localOp a v 0),
    show localOp a v 0 * localOp a v 2 = -(localOp a v 2 * localOp a v 0) from h.2 0 2 (by decide),
    neg_mul, mul_neg, mul_assoc (localOp a v 2), h.1 0, mul_one]

omit [Fintype ι] [DecidableEq ι] in
theorem pauliPair (ha : CAR a) {v w : Site ι} (h : v ≠ w) (c : Fin 4) :
    -(pauli a v c * pauli a w c) =
      pairOp (localOp a v c) (localOp a w c) * pairOp (localOp a v 0) (localOp a w 0) := by
  unfold pauli pairOp
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul,
    one_smul, neg_neg]
  rw [mul_assoc, ← mul_assoc (localOp a v 0),
      show localOp a v 0 * localOp a w c = -(localOp a w c * localOp a v 0)
        from separate ha h _ _, neg_mul,mul_neg,mul_assoc,mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem pauliAnti (ha : CAR a) (v : Site ι) {c d : Fin 4} (hc : c ≠ 0) (hd : d ≠ 0)
    (hcd : c ≠ d) : anti (pauli a v c) (pauli a v d) := by
  have h := (localCAR ha v).2
  have hx : anti (localOp a v c * localOp a v 0) (localOp a v d * localOp a v 0) :=
    anti.skip ((h d c hcd.symm).two (h d 0 hd)).symm
      (anti.pass (h 0 c hc.symm) (Commute.refl _)).symm
  unfold pauli pairOp anti
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [show localOp a v c * localOp a v 0 * (localOp a v d * localOp a v 0) = _ from hx]
  simp only [smul_neg]

end Sites

section Words

variable {V : Type} [AddCommGroup V] [Module ℂ V]


omit [Fintype ι] [DecidableEq ι] in
theorem wordComm {U : ι → Op V} {T : Op V} (hc : ∀ i, Commute T (U i)) (l : List ι) :
    Commute T (word U l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih => exact (hc i).mul_right ih

omit [Fintype ι] [DecidableEq ι] in
theorem wordSq {U : ι → Op V} (hs : ∀ i, U i * U i = 1) (hc : ∀ i j, Commute (U i) (U j))
    (l : List ι) : word U l * word U l = 1 := by
  induction l with
  | nil => exact one_mul _
  | cons i l ih =>
    change U i * word U l * (U i * word U l) = 1
    rw [(wordComm (hc i) l).symm.mul_mul_mul_comm,hs,ih,one_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem wordEig {U : ι → Op V} {s : ι → ℝ} {v : V} (he : joint U s v) (l : List ι) :
    eig (word U l) (l.map s).prod v := by
  induction l with
  | nil => exact (one_smul ℝ v).symm
  | cons i l ih =>
    change (U i * word U l) v = (s i * (l.map s).prod) • v
    rw [Module.End.mul_apply,show word U l v = _ from ih,opReal,show U i v = _ from he i,
      smul_smul,mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem wordAnti {U : ι → Op V} {T : Op V} (i : ι)
    (ha : anti T (U i)) (hc : ∀ j, j ≠ i → Commute T (U j))
    {l : List ι} (hn : l.Nodup) (hi : i ∈ l) : anti T (word U l) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    by_cases e : j=i
    · subst j
      apply anti.pass ha
      have go (t : List ι) (h : i ∉ t) : Commute T (word U t) := by
        induction t with
        | nil => exact Commute.one_right _
        | cons k t ht =>
          simp only [List.mem_cons,not_or] at h
          exact (hc k (Ne.symm h.1)).mul_right (ht h.2)
      exact go _ hn.1
    exact anti.skip (hc j e) (ih hn.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm e)))


variable {a : System ι V}

omit [DecidableEq ι] in
theorem totalSq (ha : CAR a) : total a * total a = 1 :=
  wordSq (constraintSq ha) (constraintsComm ha) _

omit [DecidableEq ι] in
theorem totalAnti (ha : CAR a) (i : Bool × Orb ι) : anti (total a) (a i) := by
  let v := (i.1,i.2.1)
  exact (wordAnti (U := constraint a) v (localOdd ha v i.2.2).symm
    (fun w h => (distantEven ha h i.2.2).symm) (Finset.nodup_toList _)
    (by simp)).symm

omit [DecidableEq ι] in
theorem totalPhysical {v : V} (h : physical a v) : eig (total a) 1 v := by
  have e := wordEig (U := constraint a) (s := fun _ => 1) h Finset.univ.toList
  simpa [total] using e

omit [Fintype ι] [DecidableEq ι] in
theorem wordExcept {U : ι → Op V} (hc : ∀ i j, Commute (U i) (U j)) (i : ι)
    {v : V} (he : ∀ j, j ≠ i → eig (U j) 1 v) {l : List ι} (hn : l.Nodup) (hi : i ∈ l) :
    word U l v = U i v := by
  have fix (j : ι) (h : j ≠ i) : U j v = v := by rw [show U j v = _ from he j h,one_smul]
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    change U j (word U l v) = U i v
    by_cases e : j=i
    · subst j
      have go (t : List ι) (h : i ∉ t) : word U t v = v := by
        induction t with
        | nil => rfl
        | cons k t ht =>
          simp only [List.mem_cons,not_or] at h
          change U k (word U t v) = v
          rw [ht h.2,fix k (Ne.symm h.1)]
      rw [go _ hn.1]
    rw [ih hn.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm e)),← Module.End.mul_apply,
      (hc j i).eq,Module.End.mul_apply,fix j e]

end Words

section Geometry

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
  {V : Type} [AddCommGroup V] [Module ℂ V]

omit [Fintype G] [DecidableEq G] in
theorem unlike (e : Bond G) : locA dy e ≠ locB dz e := by simp [locA,locB]

variable {a : System G V}

omit [Fintype G] [DecidableEq G] in
theorem linkOdd (ha : CAR a) {v : Site G} {e : Bond G} (h : isOn dy dz e v) :
    anti (constraint a v) (link dy dz a e) := by
  have m : anti (constraint a v)
      (localOp a (locA dy e) e.2.succ * localOp a (locB dz e) e.2.succ) := by
    rcases h with rfl|rfl
    · exact (localOdd ha _ _).pass (distantEven ha (unlike dy dz _) _)
    · exact anti.skip (distantEven ha (unlike dy dz _).symm _) (localOdd ha _ _)
  unfold link pairOp anti
  rw [smul_mul_assoc,mul_smul_comm,show constraint a v * _ = -(_ * constraint a v) from m,
    smul_neg]

omit [Fintype G] [DecidableEq G] in
theorem linkEven (ha : CAR a) {v : Site G} {e : Bond G} (h : ¬isOn dy dz e v) :
    Commute (constraint a v) (link dy dz a e) :=
  ((distantEven ha (Ne.symm (not_or.mp h).1) _).mul_right
    (distantEven ha (Ne.symm (not_or.mp h).2) _)).smul_right _

/-- The cells whose translation preserves which `A` sites lie in `F`. -/
def shiftStable (F : Finset (Site G)) : AddSubgroup G where
  carrier := {k | ∀ g, (false, g + k) ∈ F ↔ (false, g) ∈ F}
  add_mem' := fun {p q} hp hq g => by
    rw [← add_assoc]
    exact (hq (g + p)).trans (hp g)
  zero_mem' := fun g => by rw [add_zero]
  neg_mem' := fun {p} hp g => by
    have h := hp (g + -p)
    rw [neg_add_cancel_right] at h
    exact h.symm

omit [Fintype G] [DecidableEq G] in
theorem homogeneous (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤)
    (F : Finset (Site G)) (h : ∀ e : Bond G, locA dy e ∈ F ↔ locB dz e ∈ F)
    (v : Site G) : v ∈ F ↔ (false, (0 : G)) ∈ F := by
  have x (g : G) : (false, g) ∈ F ↔ (true, g) ∈ F := h (g, 0)
  have y (g : G) : (false, g + dy) ∈ F ↔ (true, g) ∈ F := h (g, 1)
  have z (g : G) : (false, g) ∈ F ↔ (true, g + dz) ∈ F := h (g, 2)
  have hle : AddSubgroup.closure ({dy, dz} : Set G) ≤ shiftStable F := by
    rw [AddSubgroup.closure_le]
    intro k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    show ∀ g, (false, g + k) ∈ F ↔ (false, g) ∈ F
    intro g
    rcases hk with hk | hk
    · rw [hk]
      exact (y g).trans (x g).symm
    · rw [hk]
      exact (x (g + dz)).trans (z g).symm
  have hall (k : G) : k ∈ shiftStable F := hle (by rw [hgen]; exact AddSubgroup.mem_top k)
  obtain ⟨b, g⟩ := v
  have hg : ∀ t : G, (false, t + g) ∈ F ↔ (false, t) ∈ F := hall g
  have base : (false, g) ∈ F ↔ (false, (0 : G)) ∈ F := by
    have h0 := hg 0
    rwa [zero_add] at h0
  cases b
  · exact base
  · exact (x g).symm.trans base

theorem crossing (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤)
    {F : Finset (Site G)} (hne : F.Nonempty) (h : F ≠ Finset.univ) :
    ∃ (v : Site G) (e : Bond G), v ∉ F ∧ isOn dy dz e v ∧
      locA dy e ∈ insert v F ∧ locB dz e ∈ insert v F := by
  by_contra hh
  have g (e : Bond G) : locA dy e ∈ F ↔ locB dz e ∈ F := by
    constructor
    · intro ha
      by_contra hb
      exact hh ⟨_,e,hb,Or.inr rfl,Finset.mem_insert_of_mem ha,Finset.mem_insert_self _ _⟩
    · intro hb
      by_contra ha
      exact hh ⟨_,e,ha,Or.inl rfl,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hb⟩
  obtain ⟨v,hv⟩ := hne
  exact h (Finset.eq_univ_of_forall fun t =>
    (homogeneous dy dz hgen F g t).mpr ((homogeneous dy dz hgen F g v).mp hv))

end Geometry

section Physical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
  {V : Type} [AddCommGroup V] [Module ℂ V] {a : System G V}

theorem projectNonzero {U D : Op V} (h : anti U D) {r : ℝ} (hr : r * r = 1)
    {v : V} (hv : v ≠ 0) (he : eig U r v) : v + D v ≠ 0 := by
  intro e
  have h₁ := he.reverse h
  rw [eq_neg_of_add_eq_zero_right e] at h₁
  have h₂ : eig U r (-v) := by rw [eig,map_neg,show U v = _ from he,smul_neg]
  have eq := h₁.unique h₂ (neg_ne_zero.mpr hv)
  have : r=0 := by linarith
  simp [this] at hr

theorem gaugeProject (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤) (ha : CAR a)
    (U : Gauge G) (P : V → Prop)
    (hs : ∀ u v, P v → P (v + constraint a u v)) {v : V} (hv : v ≠ 0) (hp : P v)
    (ht : eig (total a) 1 v) (he : joint (link dy dz a) (value U) v) :
    ∃ w, w ≠ 0 ∧ P w ∧ physical a w := by
  have go (F : Finset (Site G)) : F.Nonempty → ∃ y, y ≠ 0 ∧ P y ∧ eig (total a) 1 y ∧
      (∀ u ∉ F, eig (constraint a u) 1 y) ∧
      ∀ e, locA dy e ∈ F → locB dz e ∈ F → eig (link dy dz a e) (value U e) y := by
    refine Finset.strongDownwardInductionOn F ?_ (Finset.card_le_univ _)
    intro S ih _ hS
    by_cases h : S = Finset.univ
    · subst S
      exact ⟨v,hv,hp,ht,by simp,fun e _ _ => he e⟩
    obtain ⟨u,e,hu,hue,hae,hbe⟩ := crossing dy dz hgen hS h
    obtain ⟨y,hy,hp',ht',hd,hl⟩ :=
      ih (Finset.card_le_univ _) (Finset.ssubset_insert hu) (Finset.insert_nonempty _ _)
    refine ⟨_,projectNonzero (linkOdd dy dz ha hue).symm (valueSign U e) hy (hl e hae hbe),
      hs _ _ hp',ht'.add (ht'.move (wordComm (constraintsComm ha u) _).symm),?_,?_⟩
    · intro t hts
      by_cases htu : t=u
      · subst t
        rw [eig,map_add,squareApply (constraintSq ha u),one_smul,add_comm]
      have hD := hd t (by simp [htu,hts])
      exact hD.add (hD.move (constraintsComm ha t u))
    · intro f hfa hfb
      have hn : ¬isOn dy dz f u := by
        rintro (rfl|rfl) <;> contradiction
      have hL := hl f (Finset.mem_insert_of_mem hfa) (Finset.mem_insert_of_mem hfb)
      exact hL.add (hL.move (linkEven dy dz ha hn).symm)
  let i : Site G := (false,0)
  obtain ⟨y,hy,hpy,hty,hcy,_⟩ := go {i} (Finset.singleton_nonempty _)
  have h (j : Site G) (g : j ≠ i) := hcy j (by simpa using g)
  have f := wordExcept (constraintsComm ha) i h (Finset.nodup_toList Finset.univ)
    (by simp)
  refine ⟨y,hy,hpy,fun j => ?_⟩
  by_cases g : j=i
  · subst j
    rw [eig,← f]
    exact hty
  exact h j g

end Physical

section Modes

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def combine (a : ι → Op V) (u : ι → ℝ) := ∑ i, u i • a i

omit [DecidableEq ι] in
theorem anti.combine {T : Op V} {a : ι → Op V} (h : ∀ i, anti T (a i)) (u : ι → ℝ) :
    anti T (combine a u) := by
  simp only [anti, W45_M0397.combine, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, show ∀ i, T * a i = -(a i * T) from h, smul_neg, Finset.sum_neg_distrib]

theorem combineCAR {a : ι → Op V} (ha : CAR a) (u v : ι → ℝ) :
    combine a u * combine a v + combine a v * combine a u =
      (u ⬝ᵥ v) • ((1 : Op V) + 1) := by
  have h (i j : ι) : a i * a j + a j * a i =
      if i=j then (1 : Op V) + 1 else 0 := by
    by_cases e : i=j
    · subst j
      rw [ha.1,if_pos rfl]
    · rw [if_neg e,show a i * a j = -(a j * a i) from ha.2 i j e,neg_add_cancel]
  unfold combine
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,dotProduct,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  have step (j : ι) : u i • a i * v j • a j + v j • a j * u i • a i =
      (u i * v j) • (a i * a j + a j * a i) := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,mul_comm (v j)]
  simp only [step,h,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem rotateCAR {a : ι → Op V} (ha : CAR a) {L : Sq ι} (hl : orth L) :
    CAR (fun i => combine a (fun k => L k i)) := by
  have g (i j : ι) : ((fun k => L k i) ⬝ᵥ (fun k => L k j)) = if i=j then 1 else 0 := by
    change (Lᵀ * L) i j = _
    rw [Matrix.mul_eq_one_comm.mp hl, Matrix.one_apply]
  constructor
  · intro i
    have h := combineCAR ha (fun k => L k i) (fun k => L k i)
    rw [g,if_pos rfl,one_smul,← two_smul ℝ,← two_smul ℝ] at h
    exact smul_right_injective (Op V) (by norm_num : (2:ℝ) ≠ 0) h
  · intro i j e
    have h := combineCAR ha (fun k => L k i) (fun k => L k j)
    rw [g,if_neg e,zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h

def matter (a : System ι V) (b : Bool) (i : ι) := @id (Op V) (a (b,i,0))

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G) {a : System G V}

def endSite (b : Bool) (c : Fin 4) : Equiv.Perm G :=
  if b then endB dz c else endA dy c

def modes (a : System G V) (L R : Sq G) : System G V :=
  fun p => if p.2.2=0 then combine (matter a p.1) (fun j => (if p.1 then R else L) j p.2.1)
      else a (p.1, endSite dy dz p.1 p.2.2 p.2.1, p.2.2)

theorem modesCAR (ha : CAR a) {L R : Sq G} (hl : orth L) (hr : orth R) :
    CAR (modes dy dz a L R) := by
  have h (b : Bool) : CAR (fun i => combine (matter a b)
      (fun j => (if b then R else L) j i)) := by
    apply rotateCAR
    · exact ⟨fun _ => ha.1 _,fun i j g => ha.2 _ _ (by simp [g])⟩
    · split <;> assumption
  constructor
  · rintro ⟨b,i,c⟩
    simp only [modes]
    split
    · exact (h b).1 i
    · exact ha.1 _
  · rintro ⟨b,i,c⟩ ⟨d,j,f⟩ e
    simp only [modes]
    by_cases hc : c=0 <;> by_cases hf : f=0 <;> simp only [hc,hf,if_true,if_false]
    · subst c f
      by_cases g : b=d
      · subst d
        exact (h b).2 i j (by simpa using e)
      apply anti.combine
      intro u
      apply anti.symm
      apply anti.combine
      intro t
      exact ha.2 (d,u,0) (b,t,0) (by simp [Ne.symm g])
    · apply anti.symm
      apply anti.combine
      intro k
      exact ha.2 (d,endSite dy dz d f j,f) (b,k,0) (by simp [hf])
    · apply anti.combine
      intro k
      exact ha.2 (b,endSite dy dz b c i,c) (d,k,0) (by simp [hc])
    · apply ha.2
      intro ek
      simp only [Prod.mk.injEq] at ek
      obtain ⟨rfl,hq,rfl⟩ := ek
      exact e (by rw [(endSite dy dz b c).injective hq])

omit [DecidableEq G] in
theorem totalModes (ha : CAR a) (L R : Sq G) (i : Bool × Orb G) :
    anti (total a) (modes dy dz a L R i) := by
  unfold modes
  split
  · exact anti.combine (fun j => totalAnti ha _) _
  exact totalAnti ha _

omit [DecidableEq G] in
theorem modeLink (a : System G V) (L R : Sq G) (e : Bond G) :
    pairs (modes dy dz a L R) (e.1,e.2.succ) = link dy dz a e := by
  simp [pairs,modes,link,localOp,locA,locB,endSite]

end Modes

section Quadratic

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def quadratic (a : System ι V) (M : Sq ι) :=
  ∑ j, ∑ i, M i j • pairOp (matter a false i) (matter a true j)

omit [DecidableEq ι] in
theorem quadraticAdd (a : System ι V) (M N : Sq ι) :
    quadratic a (M+N) = quadratic a M + quadratic a N := by
  simp only [quadratic, Matrix.add_apply, add_smul,Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem quadraticScale (a : System ι V) (x : ℝ) (M : Sq ι) :
    quadratic a (x • M) = x • quadratic a M := by
  simp only [quadratic,Matrix.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

theorem quadraticEdge (a : System ι V) (f : ι → ι) (u : ι → ℝ) :
    quadratic a (weighted f u) =
      ∑ i, u i • pairOp (matter a false (f i)) (matter a true i) := by
  simp [quadratic,weighted,ite_smul]

theorem quadraticReturn (a : System ι V) (f : ι → ι) (u : ι → ℝ) :
    quadratic a (weighted f u)ᵀ =
      ∑ i, u i • pairOp (matter a false i) (matter a true (f i)) := by
  unfold quadratic
  rw [Finset.sum_comm]
  simp [weighted,ite_smul]

omit [DecidableEq ι] in
theorem pairCombine (a b : ι → Op V) (u v : ι → ℝ) :
    pairOp (combine a u) (combine b v) =
      ∑ j, ∑ i, (u i * v j) • pairOp (a i) (b j) := by
  unfold pairOp combine
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum,
    smul_comm Complex.I,mul_comm (v _)]

theorem quadraticDiag (a : System ι V) (L R : Sq ι) (s : ι → ℝ) :
    quadratic a (L * diagonal s * Rᵀ) =
      ∑ k, s k • pairOp (combine (matter a false) (fun i => L i k))
        (combine (matter a true) (fun i => R i k)) := by
  simp only [quadratic, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,Finset.sum_smul,pairCombine,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (f := fun k j => ∑ i, (s k * (L i k * R j k)) •
    pairOp (matter a false i) (matter a true j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_left_comm]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)

def mode (a : System G V) (L R : Sq G) (i : G) :=
  pairs (modes dy dz a L R) (i,0)

theorem modeDiag (a : System G V) (L R : Sq G) (s : G → ℝ) :
    quadratic a (L * diagonal s * Rᵀ) = ∑ i, s i • mode dy dz a L R i := by
  rw [quadraticDiag]
  rfl

def matterBond (a : System G V) (e : Bond G) :=
  pairOp (localOp a (locA dy e) 0) (localOp a (locB dz e) 0)

theorem onBonds (a : System G V) (x y z : ℝ) (U : Gauge G) :
    quadratic a (hopping dy dz x y z U) =
    ∑ e, (couplings x y z e.2 * value U e) • matterBond dy dz a e := by
  rw [hopping,quadraticAdd,quadraticAdd,quadraticScale,quadraticScale,quadraticScale,
    quadraticEdge,quadraticEdge,quadraticReturn]
  rw [Fintype.sum_prod_type (f := fun e : Bond G =>
    (couplings x y z e.2 * value U e) • matterBond dy dz a e)]
  simp only [Fin.sum_univ_three,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  rfl

end Quadratic

section Hamiltonian

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
  {V : Type} [AddCommGroup V] [Module ℂ V] {a : System G V}

omit [Fintype G] [DecidableEq G] in
theorem spinFactor (ha : CAR a) (e : Bond G) :
    spinTerm dy dz a e = link dy dz a e * matterBond dy dz a e :=
  pauliPair ha (unlike dy dz e) _

omit [Fintype G] [DecidableEq G] in
theorem matterComm (ha : CAR a) (e f : Bond G) :
    Commute (link dy dz a e) (matterBond dy dz a f) := by
  unfold link matterBond
  apply pairComm <;> apply ha.2 <;> simp

theorem linkComm (ha : CAR a) (e f : Bond G) :
    Commute (link dy dz a e) (link dy dz a f) := by
  have u : orth (1 : Sq G) := by simp [orth]
  rw [← modeLink dy dz a 1 1 e, ← modeLink dy dz a 1 1 f]
  exact pairCommutes (modesCAR dy dz ha u u) _ _

omit [Fintype G] [DecidableEq G] in
theorem linkSq (ha : CAR a) (e : Bond G) : link dy dz a e * link dy dz a e = 1 :=
  pairSquare (ha.1 _) (ha.1 _) (separate ha (unlike dy dz e) _ _)

theorem linkIntegral (ha : CAR a) (x y z : ℝ) (e : Bond G) :
    Commute (hamiltonian dy dz a x y z) (link dy dz a e) := by
  unfold hamiltonian
  apply Commute.sum_left
  intro f _
  rw [spinFactor dy dz ha]
  exact ((linkComm dy dz ha e f).mul_right (matterComm dy dz ha e f)).symm.smul_left _

omit [DecidableEq G] in
theorem spinInvariant (ha : CAR a) (x y z : ℝ) (u : Site G) :
    Commute (hamiltonian dy dz a x y z) (constraint a u) := by
  unfold hamiltonian
  apply Commute.sum_left
  intro e _
  exact (((pauliPhysical ha u (locA dy e) e.2.succ).mul_right
    (pauliPhysical ha u (locB dz e) e.2.succ)).neg_right).symm.smul_left _

theorem sectorAction (ha : CAR a) (x y z : ℝ) {U : Gauge G}
    {v : V} (he : joint (link dy dz a) (value U) v) :
    hamiltonian dy dz a x y z v = quadratic a (hopping dy dz x y z U) v := by
  rw [onBonds,hamiltonian,LinearMap.sum_apply,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [spinFactor dy dz ha,(matterComm dy dz ha e e).eq, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.mul_apply,show link dy dz a e v = _ from he e,opReal,
    smul_smul]

def level (s r : G → ℝ) := ∑ i, s i * r i

theorem sectorLevel (ha : CAR a) {x y z : ℝ} {U : Gauge G}
    {L R : Sq G} {s r : G → ℝ}
    (h : L * diagonal s * Rᵀ = hopping dy dz x y z U) {v : V}
    (he : joint (link dy dz a) (value U) v) (hm : joint (mode dy dz a L R) r v) :
    eig (hamiltonian dy dz a x y z) (level s r) v := by
  rw [eig,sectorAction dy dz ha x y z he,← h,modeDiag dy dz,LinearMap.sum_apply,level,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply,show mode dy dz a L R i v = _ from hm i,smul_smul]

end Hamiltonian

section Signs

variable {G : Type}

/-- The gauge sector whose bond signs are `+1` where `g` is `false` and `-1` where it is `true`. -/
def field (g : Bond G → Bool) : Gauge G := ⟨fun e => phase (g e), fun e => phaseSq (g e)⟩

theorem fieldValue (g : Bond G → Bool) : value (field g) = phase ∘ g := rfl

def flag (x : ℝ) := decide (x = -1)

theorem phaseFlag (x : ℝ) (hx : x*x=1) : phase (flag x) = x := by
  rcases sq_eq_one_iff.mp (show x^2=1 by rw [sq,hx]) with e|e <;> norm_num [flag,phase,e]

def occupation (U : Gauge G) (r : G → Bool) (i : Orb G) :=
  Fin.cases (motive := fun _ => Bool) (r i.1) (fun k => flag (value U (i.1,k))) i.2

theorem occZero (U : Gauge G) (r : G → Bool) (i : G) :
    occupation U r (i,0) = r i := rfl

theorem occBond (U : Gauge G) (r : G → Bool) (e : Bond G) :
    phase (occupation U r (e.1,e.2.succ)) = value U e := by
  simp only [occupation,Fin.cases_succ]
  exact phaseFlag _ (valueSign U e)

section SignsFinite

variable [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem occFlip (U : Gauge G) (r : G → Bool) (i : G) :
    occupation U (bitFlip i r) = bitFlip (i,0) (occupation U r) := by
  funext p
  obtain ⟨j,c⟩ := p
  induction c using Fin.cases with
  | zero => simp [occupation,bitFlip]
  | succ c => simp [occupation,bitFlip]

theorem parityMatter (U : Gauge G) (r : G → Bool) (i : G) :
    parity (occupation U (bitFlip i r)) = -parity (occupation U r) := by
  rw [occFlip,parityFlip]

end SignsFinite

variable [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {a : System G V} {U : Gauge G} {L R : Sq G}

omit [DecidableEq G] in
theorem occupationJoint {v : V} {r : G → Bool} :
    joint (pairs (modes dy dz a L R)) (phase ∘ occupation U r) v ↔
      joint (link dy dz a) (value U) v ∧ joint (mode dy dz a L R) (phase ∘ r) v := by
  constructor
  · intro h
    refine ⟨fun e => ?_,fun i => h (i,0)⟩
    have he := h (e.1,e.2.succ)
    rw [Function.comp_apply,occBond,modeLink] at he
    exact he
  rintro ⟨he,hm⟩ ⟨i,c⟩
  induction c using Fin.cases with
  | zero => exact hm i
  | succ j =>
    have h := he (i,j)
    rw [← occBond U r (i,j),← modeLink dy dz a L R (i,j)] at h
    exact h

end Signs

section DiagonalSector

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {a : System G V} {U : Gauge G} {L R : Sq G}
    {x y z E : ℝ} {s : G → ℝ}

/-- `E` is a level of the gauge sector `U`: a nonzero joint eigenvector of the bond operators with
signs `U`, of total constraint parity `+1`, on which the Hamiltonian reads `E`. -/
def resolved (a : System G V) (x y z : ℝ) (U : Gauge G) (E : ℝ) :=
  ∃ v, v ≠ 0 ∧ joint (link dy dz a) (value U) v ∧ eig (total a) 1 v ∧
    eig (hamiltonian dy dz a x y z) E v

theorem resolveModes (ha : CAR a) (hl : orth L) (hr : orth R)
    (h : L * diagonal s * Rᵀ = hopping dy dz x y z U) :
    resolved dy dz a x y z U E ↔ ∃ r : G → Bool, level s (phase ∘ r) = E ∧
      ∃ v, v ≠ 0 ∧ joint (pairs (modes dy dz a L R)) (phase ∘ occupation U r) v ∧
        eig (total a) 1 v := by
  constructor
  · rintro ⟨v,hv,he,ht,hen⟩
    have hm := modesCAR dy dz ha hl hr
    let P (u : V) := joint (link dy dz a) (value U) u ∧ eig (total a) 1 u ∧
      eig (quadratic a (hopping dy dz x y z U)) E u
    have hp : P v := ⟨he,ht,by rw [eig,← sectorAction dy dz ha x y z he]; exact hen⟩
    have move (i b u) (hu : P u) : P (u + phase b • mode dy dz a L R i u) := by
      refine ⟨fun e => (hu.1 e).add (((hu.1 e).move ?_).scale _),
        hu.2.1.add ((hu.2.1.move (evenComm (totalModes dy dz ha L R) _)).scale _),
        hu.2.2.add ((hu.2.2.move ?_).scale _)⟩
      · rw [← modeLink dy dz a L R e]
        exact pairCommutes hm _ _
      · rw [← h, modeDiag dy dz]
        apply Commute.sum_left
        intro j _
        exact (pairCommutes hm (j,0) (i,0)).smul_left _
    obtain ⟨r,u,hu,hp',hu'⟩ := jointSelect (mode dy dz a L R)
      (fun i => pairsSq hm (i,0)) (fun i j => pairCommutes hm (i,0) (j,0)) P move hv hp
    have en : eig (hamiltonian dy dz a x y z) E u := by
      rw [eig,sectorAction dy dz ha x y z hp'.1]
      exact hp'.2.2
    exact ⟨r,(sectorLevel dy dz ha h hp'.1 hu').unique en hu,u,hu,
      (occupationJoint dy dz).mpr ⟨hp'.1,hu'⟩,hp'.2.1⟩
  · rintro ⟨r,rfl,v,hv,hv',ht⟩
    obtain ⟨he,hm⟩ := (occupationJoint dy dz).mp hv'
    exact ⟨v,hv,he,ht,sectorLevel dy dz ha h he hm⟩

theorem sectorParity (ha : CAR a)
    (hdim : Module.finrank ℂ V = Fintype.card (Orb G → Bool))
    (hl : orth L) (hr : orth R) (h : L * diagonal s * Rᵀ = hopping dy dz x y z U) :
    ∃ p : ℝ, p*p=1 ∧
      (∃ v, v ≠ 0 ∧ joint (pairs (modes dy dz a L R)) (fun _ => 1) v ∧ eig (total a) p v) ∧
      ∀ e : ℝ, resolved dy dz a x y z U e ↔ ∃ r : G → Bool,
        level s (phase ∘ r) = e ∧ p * parity (occupation U r) = 1 := by
  obtain ⟨p,hp,hp'⟩ := parityRule (modesCAR dy dz ha hl hr) hdim (totalSq ha)
    (totalModes dy dz ha L R)
  refine ⟨p,hp,?_,?_⟩
  · exact (hp' (Function.const _ false) p).mpr (by rw [parityConst, mul_one])
  intro e
  rw [resolveModes dy dz ha hl hr h]
  exact exists_congr fun r => and_congr_right fun _ => hp' (occupation U r) 1

end DiagonalSector

section Flux

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
  {V : Type} [AddCommGroup V] [Module ℂ V] {a : System G V}

def edgePhase (q : Site G → ℝ) (e : Bond G) := q (locA dy e) * q (locB dz e)

/-- A list of bonds that meets every site an even number of times. -/
def closed (l : List (Bond G)) := ∀ q, signVec q → (l.map (edgePhase dy dz q)).prod = 1

def spinFlip (u v : Site G) : ℝ := if v=u then -1 else 1

omit [AddCommGroup G] [Fintype G] in
theorem spinFlipSign (u : Site G) : signVec (spinFlip u) := by
  intro v
  unfold spinFlip
  split <;> norm_num

omit [Fintype G] in
theorem edgeFlip (u : Site G) (e : Bond G) :
    edgePhase dy dz (spinFlip u) e = if locA dy e=u ∨ locB dz e=u then -1 else 1 := by
  have h := unlike dy dz e
  unfold edgePhase spinFlip
  by_cases ha : locA dy e = u
  · have hb : locB dz e ≠ u := fun hb => h (ha.trans hb.symm)
    simp [ha, hb]
  · by_cases hb : locB dz e = u
    · simp [ha, hb]
    · simp [ha, hb]

omit [Fintype G] in
theorem wordConstraint (ha : CAR a) (u : Site G) (l : List (Bond G)) :
    constraint a u * word (link dy dz a) l =
      (l.map (edgePhase dy dz (spinFlip u))).prod •
        (word (link dy dz a) l * constraint a u) := by
  induction l with
  | nil => simp [word]
  | cons e l ih =>
    change constraint a u * (link dy dz a e * word (link dy dz a) l) =
      (edgePhase dy dz (spinFlip u) e * (l.map (edgePhase dy dz (spinFlip u))).prod) •
        (link dy dz a e * word (link dy dz a) l * constraint a u)
    rw [edgeFlip dy dz,← mul_assoc, ← smul_smul, mul_assoc (link dy dz a e)]
    by_cases h : locA dy e=u ∨ locB dz e=u
    · rw [if_pos h, show constraint a u * link dy dz a e = -(link dy dz a e * constraint a u)
        from linkOdd dy dz ha h, neg_mul, mul_assoc,ih,mul_smul_comm,neg_smul,one_smul]
    rw [if_neg h,(linkEven dy dz ha h).eq,mul_assoc,ih,mul_smul_comm,one_smul]

omit [Fintype G] in
theorem fluxInvariant (ha : CAR a) (u : Site G) {l : List (Bond G)}
    (hc : closed dy dz l) : Commute (word (link dy dz a) l) (constraint a u) := by
  symm
  rw [Commute,SemiconjBy,wordConstraint dy dz ha,hc _ (spinFlipSign u),one_smul]

/-- The Hamiltonian commutes with the product of the bond operators along any list of bonds. -/
theorem fluxConserved (ha : CAR a) (x y z : ℝ) (l : List (Bond G)) :
    Commute (hamiltonian dy dz a x y z) (word (link dy dz a) l) :=
  wordComm (fun e => linkIntegral dy dz ha x y z e) l

/-- Products of bond operators along any two lists of bonds commute. -/
theorem fluxCommute (ha : CAR a) (l m : List (Bond G)) :
    Commute (word (link dy dz a) l) (word (link dy dz a) m) :=
  wordComm (fun e => (wordComm (fun f => linkComm dy dz ha e f) l).symm) m

/-- The product of the bond operators along any list of bonds squares to one. -/
theorem fluxSquare (ha : CAR a) (l : List (Bond G)) :
    word (link dy dz a) l * word (link dy dz a) l = 1 :=
  wordSq (linkSq dy dz ha) (linkComm dy dz ha) l

omit [Fintype G] [DecidableEq G] in
theorem hexClosed (g : G) : closed dy dz (hexagon dy dz g) := by
  intro q h
  change (q (false, g + dy) * q (true, g)) *
    ((q (false, g + dy) * q (true, g + dy + dz)) *
    ((q (false, g + dy + dz) * q (true, g + dy + dz)) *
    ((q (false, g + dz + dy) * q (true, g + dz)) *
    ((q (false, g) * q (true, g + dz)) * ((q (false, g) * q (true, g)) * 1))))) = 1
  rw [add_right_comm g dz dy]
  have e : ∀ i, q i * q i = 1 := h
  calc
    _ = (q (false, g + dy) * q (false, g + dy)) * (q (true, g) * q (true, g)) *
        (q (true, g + dy + dz) * q (true, g + dy + dz)) *
        (q (false, g + dy + dz) * q (false, g + dy + dz)) *
        (q (true, g + dz) * q (true, g + dz)) * (q (false, g) * q (false, g)) := by ring
    _ = 1 := by simp only [e, mul_one]

end Flux

section Spectrum

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {a : System G V} {U : Gauge G} {x y z E : ℝ}

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem flatFlux (l : List (Bond G)) : flux (flat G) l = 1 := by
  have h : value (flat G) = fun _ => 1 := rfl
  simp [flux,h]

/-- `E` is an energy of the constrained system: the Hamiltonian reads `E` on a nonzero state with
every site constraint `D = 1`. -/
def physicalLevel (a : System G V) (x y z E : ℝ) :=
  ∃ v : V, v ≠ 0 ∧ physical a v ∧ eig (hamiltonian dy dz a x y z) E v

/-- A constrained energy level whose state carries the flux of the gauge sector `U` around every
closed list of bonds. -/
def fluxLevel (a : System G V) (x y z : ℝ) (U : Gauge G) (E : ℝ) :=
  ∃ v : V, v ≠ 0 ∧ physical a v ∧ eig (hamiltonian dy dz a x y z) E v ∧
    ∀ l : List (Bond G), closed dy dz l → eig (word (link dy dz a) l) (flux U l) v

theorem physicalFromSector (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤) (ha : CAR a)
    (h : resolved dy dz a x y z U E) : fluxLevel dy dz a x y z U E := by
  obtain ⟨v,hv,he,ht,hH⟩ := h
  let P := fun t => eig (hamiltonian dy dz a x y z) E t ∧ ∀ l : List (Bond G),
    closed dy dz l → eig (word (link dy dz a) l) (flux U l) t
  have stable (u v) (h : P v) : P (v + constraint a u v) :=
    ⟨h.1.add (h.1.move (spinInvariant dy dz ha x y z u)),fun l hl =>
      (h.2 l hl).add ((h.2 l hl).move (fluxInvariant dy dz ha u hl))⟩
  obtain ⟨u,hu,hP,hp⟩ := gaugeProject dy dz hgen ha U P stable hv
    ⟨hH,fun l _ => wordEig he l⟩ ht he
  exact ⟨u,hu,hp,hP⟩

theorem sectorFromPhysical (ha : CAR a) (h : physicalLevel dy dz a x y z E) :
    ∃ U, resolved dy dz a x y z U E := by
  obtain ⟨v,hv,hp,hH⟩ := h
  let P := fun u => eig (total a) 1 u ∧ eig (hamiltonian dy dz a x y z) E u
  have stable (e b u) (h : P u) : P (u + phase b • link dy dz a e u) := by
    have ht : Commute (total a) (link dy dz a e) :=
      ((totalAnti ha _).two (totalAnti ha _)).smul_right _
    exact ⟨h.1.add ((h.1.move ht).scale _),
      h.2.add ((h.2.move (linkIntegral dy dz ha x y z e)).scale _)⟩
  obtain ⟨g,u,hu,hP,he⟩ := jointSelect _ (linkSq dy dz ha) (linkComm dy dz ha) P stable hv
    ⟨totalPhysical hp,hH⟩
  exact ⟨field g,u,hu,by rw [fieldValue]; exact he,hP⟩

/-- **The full spectrum of the constrained Majorana system.** `E` is an energy of a state with every
constraint `D = 1` exactly when it is a signed sum of the singular values of the hopping matrix of
some gauge sector whose occupation pattern has the allowed parity. -/
theorem fullSpectrum (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤) (ha : CAR a)
    (hdim : Module.finrank ℂ V = Fintype.card (Orb G → Bool)) (x y z E : ℝ) :
    physicalLevel dy dz a x y z E ↔ ∃ U : Gauge G,
      ∃ (L R : Sq G) (s : G → ℝ) (p : ℝ),
        orth L ∧ orth R ∧ (∀ i, 0 ≤ s i) ∧ L * diagonal s * Rᵀ = hopping dy dz x y z U ∧
        (∃ v, v ≠ 0 ∧ joint (pairs (modes dy dz a L R)) (fun _ => 1) v ∧
          eig (total a) p v) ∧
        ∃ r : G → Bool, level s (phase ∘ r) = E ∧ p * parity (occupation U r) = 1 := by
  constructor
  · intro h
    obtain ⟨U,hU⟩ := sectorFromPhysical dy dz ha h
    obtain ⟨L,R,s,hl,hr,hs,hd,_⟩ := singularFactor (hopping dy dz x y z U)
    obtain ⟨p,_,hp,hE⟩ := sectorParity dy dz ha hdim hl hr hd
    exact ⟨U,L,R,s,p,hl,hr,hs,hd,hp,(hE E).mp hU⟩
  rintro ⟨U,L,R,s,p,hl,hr,_,hd,hp,r,he,hpar⟩
  obtain ⟨q,_,hq⟩ := parityRule (modesCAR dy dz ha hl hr) hdim (totalSq ha)
    (totalModes dy dz ha L R)
  have eq := (hq (Function.const _ false) p).mp hp
  rw [parityConst, mul_one] at eq
  subst q
  have hs := (resolveModes dy dz ha hl hr hd).mpr ⟨r,he,(hq (occupation U r) 1).mpr hpar⟩
  obtain ⟨v,hv,hp',hen,_⟩ := physicalFromSector dy dz hgen ha hs
  exact ⟨v,hv,hp',hen⟩

end Spectrum

section Excitations

section Levels

variable {G : Type} [Fintype G] [DecidableEq G]

/-- Every matter mode in its lower state. -/
def vacuum (G : Type) : G → Bool := Function.const G true

omit [DecidableEq G] in
theorem vacuumLevel (s : G → ℝ) :
    level s (phase ∘ vacuum G) = -∑ i, s i := by
  simp [level,vacuum,phase,Finset.sum_neg_distrib]

theorem flipLevel (s : G → ℝ) (r : G → Bool) (i : G) :
    level s (phase ∘ bitFlip i r) = level s (phase ∘ r) - 2 * (s i * phase (r i)) := by
  have h (j : G) : s j * (phase ∘ bitFlip i r) j =
      s j * (phase ∘ r) j - (if i=j then 2 * (s i * phase (r i)) else 0) := by
    by_cases e : i=j
    · subst j
      simp [bitFlip]
      ring
    simp [bitFlip,e,Ne.symm e]
  simp only [level,h,Finset.sum_sub_distrib,Fintype.sum_ite_eq]

omit [DecidableEq G] in
theorem levelBound {s : G → ℝ} (hs : ∀ i, 0 ≤ s i) (r : G → Bool) :
    -∑ i, s i ≤ level s (phase ∘ r) := by
  rw [← Finset.sum_neg_distrib,level]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Function.comp_apply]
  cases r i <;> simp [phase,hs]

theorem levelExtra {s : G → ℝ} (hs : ∀ i, 0 ≤ s i)
    {r : G → Bool} (hr : r ≠ vacuum G) :
    ∃ i, -(∑ j, s j) + 2 * s i ≤ level s (phase ∘ r) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  have h : phase (r i) = 1 := by cases e : r i <;> simp_all [phase,vacuum]
  have g := levelBound hs (bitFlip i r)
  rw [flipLevel,h,mul_one] at g
  exact ⟨i,by linarith⟩

end Levels

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {a : System G V} {U : Gauge G} {x y z E : ℝ}

/-- The vacuum energy of a gauge sector: minus the sum of the singular values of its hopping matrix. -/
def energy (x y z : ℝ) (U : Gauge G) := -nuclear (hopping dy dz x y z U)

theorem lowerSector (ha : CAR a) (h : resolved dy dz a x y z U E) :
    energy dy dz x y z U ≤ E := by
  obtain ⟨L,R,s,hl,hr,hs,hd,he⟩ := singularFactor (hopping dy dz x y z U)
  obtain ⟨r,rfl,_⟩ := (resolveModes dy dz ha hl hr hd).mp h
  rw [energy,he]
  exact levelBound hs r

theorem excitedPair (ha : CAR a)
    (hdim : Module.finrank ℂ V = Fintype.card (Orb G → Bool))
    {L R : Sq G} {s : G → ℝ}
    (hl : orth L) (hr : orth R) (hd : L * diagonal s * Rᵀ = hopping dy dz x y z U)
    (h : resolved dy dz a x y z U E) :
    ∃ r, E = level s (phase ∘ r) ∧ ∀ i j : G, i ≠ j →
      resolved dy dz a x y z U (E - 2 * (s i * phase (r i)) - 2 * (s j * phase (r j))) := by
  obtain ⟨p,_,_,hp⟩ := sectorParity dy dz ha hdim hl hr hd
  obtain ⟨r,rfl,hpar⟩ := (hp E).mp h
  refine ⟨r,rfl,fun i j hij => (hp _).mpr ⟨bitFlip j (bitFlip i r),?_,?_⟩⟩
  · rw [flipLevel,flipLevel,show bitFlip i r j = r j from if_neg (Ne.symm hij)]
  rw [parityMatter,parityMatter,neg_neg,hpar]

end Excitations

section SectorGround

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
    {V : Type} [AddCommGroup V] [Module ℂ V] {a : System G V}

/-- **The lowest level of a gauge sector**: the vacuum energy when the parity rule allows the
vacuum, otherwise the vacuum energy plus twice the smallest singular value; it is attained. -/
theorem sectorFloor (ha : CAR a)
    (hdim : Module.finrank ℂ V = Fintype.card (Orb G → Bool)) (x y z : ℝ) (U : Gauge G) :
    ∃ (s : G → ℝ) (i : G) (e : ℝ), (∀ j, 0 ≤ s j) ∧
      (∀ j, s i ≤ s j) ∧ nuclear (hopping dy dz x y z U) = ∑ j, s j ∧
      (e = energy dy dz x y z U ∨ e = energy dy dz x y z U + 2 * s i) ∧
      resolved dy dz a x y z U e ∧ ∀ t, resolved dy dz a x y z U t → e ≤ t := by
  obtain ⟨L,R,s,hl,hr,hs,hd,he⟩ := singularFactor (hopping dy dz x y z U)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  obtain ⟨p,hp,_,h⟩ := sectorParity dy dz ha hdim hl hr hd
  let r := vacuum G
  have ev : level s (phase ∘ r) = energy dy dz x y z U := by rw [vacuumLevel,energy,he]
  by_cases e : p * parity (occupation U r) = 1
  · exact ⟨s,i,energy dy dz x y z U,hs,fun j => hi j (Finset.mem_univ _),he,Or.inl rfl,
      (h _).mpr ⟨r,ev,e⟩,fun _ ht => lowerSector dy dz ha ht⟩
  have ep : p * parity (occupation U r) = -1 := by
    exact (sq_eq_one_iff.mp (show (p * parity (occupation U r))^2 = 1 by
      rw [sq,mul_mul_mul_comm,hp,paritySq,one_mul])).resolve_left e
  refine ⟨s,i,energy dy dz x y z U + 2 * s i,hs,fun j => hi j (Finset.mem_univ _),he,
      Or.inr rfl,(h _).mpr ⟨bitFlip i r,?_,?_⟩,?_⟩
  · rw [flipLevel,ev,show phase (r i) = -1 from rfl]
    ring
  · rw [parityMatter,mul_neg,ep,neg_neg]
  intro t ht
  obtain ⟨v,rfl,eh⟩ := (h t).mp ht
  have ne : v ≠ r := by rintro rfl; contradiction
  obtain ⟨j,hj⟩ := levelExtra hs ne
  rw [energy,he]
  linarith [hi j (Finset.mem_univ _)]

end SectorGround

section Insertions

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
    {V : Type} [AddCommGroup V] [Module ℂ V] {a : System G V}

/-- The gauge sector with the sign of the single z-bond `(g, 2)` reversed. -/
def twoFlux (g : G) : Gauge G := field fun e => decide (e = (g, 2))

omit [Fintype G] in
/-- Reversing one z-bond reverses the flux of exactly the two hexagons that contain it. -/
theorem twoFluxPattern (hdy : dy ≠ 0) (g h : G) :
    flux (twoFlux g) (hexagon dy dz h) = if h = g ∨ h + dy = g then -1 else 1 := by
  rw [flux,twoFlux,fieldValue]
  simp only [hexagon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Function.comp_apply,Prod.mk.injEq]
  by_cases h1 : h = g
  · subst h1
    have h2 : h + dy ≠ h := fun e => hdy (by simpa using e)
    simp [phase,h2]
  · by_cases h2 : h + dy = g
    · simp [phase,h1,h2]
    · simp [phase,h1,h2]

/-- **A pair of flux excitations.** For all couplings there is an energy eigenstate with every
constraint `D = 1` whose flux is `-1` on exactly the two hexagons sharing the z-bond `(g, 2)` and
`+1` on every other hexagon. -/
theorem createTwoFlux (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤) (ha : CAR a)
    (hdim : Module.finrank ℂ V = Fintype.card (Orb G → Bool)) (hdy : dy ≠ 0)
    (x y z : ℝ) (g : G) :
    ∃ (E : ℝ) (v : V), v ≠ 0 ∧ physical a v ∧
      eig (hamiltonian dy dz a x y z) E v ∧
      ∀ h, eig (word (link dy dz a) (hexagon dy dz h))
        (if h = g ∨ h + dy = g then -1 else 1) v := by
  obtain ⟨_,_,E,_,_,_,_,he,_⟩ := sectorFloor dy dz ha hdim x y z (twoFlux g)
  obtain ⟨v,hv,hp,hen,hf⟩ := physicalFromSector dy dz hgen ha he
  exact ⟨E,v,hv,hp,hen,fun h => by
    rw [← twoFluxPattern dy dz hdy]
    exact hf _ (hexClosed dy dz h)⟩

end Insertions

end MajoranaSolution

end PartA

section PartP

open Matrix

/-! ## 7. Pauli families, exchange signs and the plaquette operator

The algebra is done once, for operators on any complex space. A Pauli family is a pair of families
`X`, `Z` of operators indexed by sites: each squares to one, `X j` and `Z j` anticommute, and operators
at different sites commute. `sig X Z` is the triple `X`, `i X Z`, `Z`. The spin operators of the model
are the family `sx`, `sz`, and `sigma = sig sx sz`. -/

section PauliFamily

variable {ι : Type} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem pairAntiRight {A B : Op V} (h : anti A B) : anti B (pairOp A B) := by
  have e : B * (A * B) = -(A * B * B) := h.symm.pass (Commute.refl B)
  unfold pairOp anti
  rw [mul_smul_comm, smul_mul_assoc, e, smul_neg]

theorem pairMulLeft {A B : Op V} (ha : A * A = 1) : A * pairOp A B = Complex.I • B := by
  unfold pairOp
  rw [mul_smul_comm, ← mul_assoc, ha, one_mul]

theorem pairMulRight {A B : Op V} (hb : B * B = 1) : pairOp A B * B = Complex.I • A := by
  unfold pairOp
  rw [smul_mul_assoc, mul_assoc, hb, mul_one]

theorem pairMulSwap {A B : Op V} (h : anti A B) : B * A = Complex.I • pairOp A B := by
  unfold pairOp
  rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  exact h.symm

theorem pairMulFirst {A B : Op V} (ha : A * A = 1) (h : anti A B) :
    pairOp A B * A = -(Complex.I • B) := by
  have e : B * A = -(A * B) := h.symm
  unfold pairOp
  rw [smul_mul_assoc, mul_assoc, e, mul_neg, ← mul_assoc, ha, one_mul, smul_neg]

theorem smulMul3 (a b c : ℂ) (A B C : Op V) :
    (a • A) * ((b • B) * (c • C)) = (a * b * c) • (A * B * C) := by
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul,
    smul_smul, mul_assoc A B C]

/-- A Pauli family: `X j` and `Z j` square to one and anticommute; different sites commute. -/
structure PauliFam (X Z : ι → Op V) : Prop where
  xx : ∀ j, X j * X j = 1
  zz : ∀ j, Z j * Z j = 1
  xz : ∀ j, anti (X j) (Z j)
  xComm : ∀ i j, Commute (X i) (X j)
  zComm : ∀ i j, Commute (Z i) (Z j)
  xzComm : ∀ i j, i ≠ j → Commute (X i) (Z j)

/-- The three components built from a Pauli family: `X`, `i X Z`, `Z`. -/
def sig (X Z : ι → Op V) (c : Fin 3) (j : ι) : Op V :=
  if c = 0 then X j else if c = 1 then pairOp (X j) (Z j) else Z j

theorem fin3Cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

variable {X Z : ι → Op V}

theorem sig_sq (h : PauliFam X Z) (c : Fin 3) (j : ι) : sig X Z c j * sig X Z c j = 1 := by
  rcases fin3Cases c with rfl | rfl | rfl
  · exact h.xx j
  · exact pairSquare (h.xx j) (h.zz j) (h.xz j)
  · exact h.zz j

theorem sig_mul_01 (h : PauliFam X Z) (j : ι) :
    sig X Z 0 j * sig X Z 1 j = Complex.I • sig X Z 2 j := pairMulLeft (h.xx j)

theorem sig_mul_12 (h : PauliFam X Z) (j : ι) :
    sig X Z 1 j * sig X Z 2 j = Complex.I • sig X Z 0 j := pairMulRight (h.zz j)

theorem sig_mul_20 (h : PauliFam X Z) (j : ι) :
    sig X Z 2 j * sig X Z 0 j = Complex.I • sig X Z 1 j := pairMulSwap (h.xz j)

theorem sig_mul_10 (h : PauliFam X Z) (j : ι) :
    sig X Z 1 j * sig X Z 0 j = -(Complex.I • sig X Z 2 j) := pairMulFirst (h.xx j) (h.xz j)

/-- Components at different sites commute. -/
theorem sig_comm_of_ne (h : PauliFam X Z) {s t : ι} (hst : s ≠ t) (c d : Fin 3) :
    Commute (sig X Z c s) (sig X Z d t) := by
  have cXX : Commute (X s) (X t) := h.xComm s t
  have cXZ : Commute (X s) (Z t) := h.xzComm s t hst
  have cZX : Commute (Z s) (X t) := (h.xzComm t s (Ne.symm hst)).symm
  have cZZ : Commute (Z s) (Z t) := h.zComm s t
  have cPX : Commute (X s * Z s) (X t) := cXX.mul_left cZX
  have cPZ : Commute (X s * Z s) (Z t) := cXZ.mul_left cZZ
  rcases fin3Cases c with rfl | rfl | rfl <;> rcases fin3Cases d with rfl | rfl | rfl
  · exact cXX
  · exact (cXX.mul_right cXZ).smul_right Complex.I
  · exact cXZ
  · exact cPX.smul_left Complex.I
  · exact ((cPX.mul_right cPZ).smul_left Complex.I).smul_right Complex.I
  · exact cPZ.smul_left Complex.I
  · exact cZX
  · exact (cZX.mul_right cZZ).smul_right Complex.I
  · exact cZZ

/-- Different components at one site anticommute. -/
theorem sig_anti_of_ne (h : PauliFam X Z) {c d : Fin 3} (hcd : c ≠ d) (j : ι) :
    anti (sig X Z c j) (sig X Z d j) := by
  rcases fin3Cases c with rfl | rfl | rfl <;> rcases fin3Cases d with rfl | rfl | rfl
  · exact absurd rfl hcd
  · exact pairAnti (h.xz j)
  · exact h.xz j
  · exact (pairAnti (h.xz j)).symm
  · exact absurd rfl hcd
  · exact (pairAntiRight (h.xz j)).symm
  · exact (h.xz j).symm
  · exact pairAntiRight (h.xz j)
  · exact absurd rfl hcd

/-- The sign picked up when `sig c s` and `sig d t` are exchanged: `-1` exactly when they sit at the
same site and are different components. -/
def pauliSign [DecidableEq ι] (c d : Fin 3) (s t : ι) : ℂ := if s = t ∧ c ≠ d then -1 else 1

theorem pauliSign_same [DecidableEq ι] (c : Fin 3) (s t : ι) : pauliSign c c s t = 1 := by
  simp [pauliSign]

theorem pauliSign_of_ne [DecidableEq ι] (c d : Fin 3) {s t : ι} (h : s ≠ t) :
    pauliSign c d s t = 1 := by
  simp [pauliSign, h]

theorem pauliSign_diff [DecidableEq ι] {c d : Fin 3} (h : c ≠ d) (s t : ι) :
    pauliSign c d s t = if s = t then -1 else 1 := by
  simp [pauliSign, h]

/-- `A B = ε B A`. -/
def sgnComm (ε : ℂ) (A B : Op V) : Prop := A * B = ε • (B * A)

theorem sgnComm.mul_left {ε δ : ℂ} {A B C : Op V} (h1 : sgnComm ε A C) (h2 : sgnComm δ B C) :
    sgnComm (ε * δ) (A * B) C := by
  have e1 : A * C = ε • (C * A) := h1
  have e2 : B * C = δ • (C * B) := h2
  change A * B * C = (ε * δ) • (C * (A * B))
  rw [mul_assoc, e2, mul_smul_comm, ← mul_assoc, e1, smul_mul_assoc, smul_smul, mul_assoc,
    mul_comm δ ε]

theorem sgnComm.mul_right {ε δ : ℂ} {A B C : Op V} (h1 : sgnComm ε A B) (h2 : sgnComm δ A C) :
    sgnComm (ε * δ) A (B * C) := by
  have e1 : A * B = ε • (B * A) := h1
  have e2 : A * C = δ • (C * A) := h2
  change A * (B * C) = (ε * δ) • (B * C * A)
  rw [← mul_assoc, e1, smul_mul_assoc, mul_assoc, e2, mul_smul_comm, smul_smul, mul_assoc]

theorem sgnComm.commute {A B : Op V} (h : sgnComm 1 A B) : Commute A B := by
  have e : A * B = (1 : ℂ) • (B * A) := h
  rw [one_smul] at e
  exact e

theorem sig_pauliSign [DecidableEq ι] (h : PauliFam X Z) (c d : Fin 3) (s t : ι) :
    sgnComm (pauliSign c d s t) (sig X Z c s) (sig X Z d t) := by
  unfold sgnComm
  by_cases hst : s = t
  · subst hst
    by_cases hcd : c = d
    · subst hcd
      rw [pauliSign_same, one_smul]
    · rw [pauliSign_diff hcd, if_pos rfl, neg_smul, one_smul]
      exact sig_anti_of_ne h hcd s
  · rw [pauliSign_of_ne c d hst, one_smul]
    exact (sig_comm_of_ne h hst c d).eq

theorem sigTripleA (h : PauliFam X Z) (a1 a2 a0 : ι) :
    sig X Z 1 a1 * (sig X Z 2 a1 * (sig X Z 0 a2 * (sig X Z 1 a2 * (sig X Z 2 a0 * sig X Z 0 a0)))) =
      -(Complex.I • (sig X Z 0 a1 * sig X Z 2 a2 * sig X Z 1 a0)) := by
  rw [sig_mul_20 h a0, ← mul_assoc (sig X Z 0 a2), sig_mul_01 h a2, ← mul_assoc (sig X Z 1 a1),
    sig_mul_12 h a1, smulMul3, Complex.I_mul_I, neg_one_mul, neg_smul]

theorem sigTripleB (h : PauliFam X Z) {b0 b2 b1 : ι} (hc : Commute (sig X Z 1 b2) (sig X Z 0 b0)) :
    sig X Z 1 b0 * (sig X Z 2 b2 * (sig X Z 0 b2 * (sig X Z 1 b1 * (sig X Z 2 b1 * sig X Z 0 b0)))) =
      Complex.I • (sig X Z 2 b0 * sig X Z 1 b2 * sig X Z 0 b1) := by
  have ex : sig X Z 0 b1 * sig X Z 0 b0 = sig X Z 0 b0 * sig X Z 0 b1 := (h.xComm b1 b0).eq
  rw [← mul_assoc (sig X Z 1 b1), sig_mul_12 h b1, smul_mul_assoc, ex,
    ← mul_assoc (sig X Z 2 b2), sig_mul_20 h b2, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul, one_smul, hc.left_comm,
    ← mul_assoc (sig X Z 1 b0), sig_mul_10 h b0, neg_mul, neg_neg, smul_mul_assoc,
    ← mul_assoc (sig X Z 2 b0)]

/-- A product of pairs splits into the product of the first entries times the product of the second
entries when every second entry commutes with every first entry. -/
theorem spinProdSplit (l : List (Op V × Op V)) (h : ∀ p ∈ l, ∀ q ∈ l, Commute p.2 q.1) :
    (l.map (fun p => p.1 * p.2)).prod = (l.map Prod.fst).prod * (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hc : Commute p.2 (l.map Prod.fst).prod := by
      apply Commute.list_prod_right
      intro A hA
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
      exact h p (by simp) q (by simp [hq])
    simp only [List.map_cons, List.prod_cons]
    rw [ih (fun a ha b hb => h a (by simp [ha]) b (by simp [hb])),
      mul_assoc p.1, ← mul_assoc p.2, hc.eq]
    simp only [mul_assoc]

theorem spinProdSplitRev (l : List (Op V × Op V)) (h : ∀ p ∈ l, ∀ q ∈ l, Commute p.2 q.1) :
    (l.map (fun p => p.1 * p.2)).prod = (l.map Prod.snd).prod * (l.map Prod.fst).prod := by
  have hc : Commute (l.map Prod.snd).prod (l.map Prod.fst).prod := by
    apply Commute.list_prod_left
    intro B hB
    apply Commute.list_prod_right
    intro A hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hB
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
    exact h p hp q hq
  rw [spinProdSplit l h, hc.eq]

theorem spinSqMul {A B : Op V} (ha : A * A = 1) (hb : B * B = 1) (h : Commute A B) :
    A * B * (A * B) = 1 := by
  rw [h.symm.mul_mul_mul_comm, ha, hb, one_mul]

end PauliFamily

/-! ### Exchange signs on the two sublattices -/

section SubSigns

variable {α : Type} [DecidableEq α]

theorem pauliSign_ba (c d : Fin 3) (s t : α) :
    pauliSign c d ((true, s) : Bool × α) (false, t) = 1 := pauliSign_of_ne c d (by simp)

theorem pauliSign_ab (c d : Fin 3) (s t : α) :
    pauliSign c d ((false, s) : Bool × α) (true, t) = 1 := pauliSign_of_ne c d (by simp)

theorem pauliSign_cell {c d : Fin 3} (h : c ≠ d) (b : Bool) (s t : α) :
    pauliSign c d ((b, s) : Bool × α) (b, t) = if s = t then -1 else 1 := by
  rw [pauliSign_diff h]
  simp

end SubSigns

/-! ### The plaquette operator of a Pauli family on the honeycomb torus

`plaqOp (sig X Z) dy dz g` commutes with every bond term (for every torus, with no condition on the
shifts). When `dy + dz ≠ 0` it is the ordered product of the six bond terms around its hexagon; then
plaquette operators commute with each other, and on six distinct corners each squares to one. -/

section Plaquette

variable {G : Type} [AddCommGroup G] {V : Type} [AddCommGroup V] [Module ℂ V]
  {X Z : Site G → Op V}

omit [AddCommGroup G] in
theorem sig_comm_ba (h : PauliFam X Z) (c d : Fin 3) (s t : G) :
    Commute (sig X Z c (true, s)) (sig X Z d (false, t)) := sig_comm_of_ne h (by simp) c d

theorem locA_x (dy g : G) : locA dy (g, 0) = (false, g) := rfl

theorem locA_y (dy g : G) : locA dy (g, 1) = (false, g + dy) := rfl

theorem locA_z (dy g : G) : locA dy (g, 2) = (false, g) := rfl

theorem locB_x (dz g : G) : locB dz (g, 0) = (true, g) := rfl

theorem locB_y (dz g : G) : locB dz (g, 1) = (true, g) := rfl

theorem locB_z (dz g : G) : locB dz (g, 2) = (true, g + dz) := rfl

/-- The six-factor operator of the hexagon of cell `g`: at each corner the component of the bond
type that leaves the hexagon there. -/
def plaqOp (S : Fin 3 → Site G → Op V) (dy dz g : G) : Op V :=
  S 2 (true, g) * S 0 (false, g + dy) * S 1 (true, g + dy + dz) * S 2 (false, g + dy + dz) *
    S 0 (true, g + dz) * S 1 (false, g)

/-- The sign picked up when the plaquette operator is moved past `sig c s`. -/
def plaqSign [DecidableEq G] (dy dz g : G) (c : Fin 3) (s : Site G) : ℂ :=
  pauliSign 2 c (true, g) s * pauliSign 0 c (false, g + dy) s *
    pauliSign 1 c (true, g + dy + dz) s * pauliSign 2 c (false, g + dy + dz) s *
    pauliSign 0 c (true, g + dz) s * pauliSign 1 c (false, g) s

theorem plaqOp_sgnComm [DecidableEq G] (h : PauliFam X Z) (dy dz g : G) (c : Fin 3) (s : Site G) :
    sgnComm (plaqSign dy dz g c s) (plaqOp (sig X Z) dy dz g) (sig X Z c s) :=
  (((((sig_pauliSign h 2 c (true, g) s).mul_left (sig_pauliSign h 0 c (false, g + dy) s)).mul_left
    (sig_pauliSign h 1 c (true, g + dy + dz) s)).mul_left
    (sig_pauliSign h 2 c (false, g + dy + dz) s)).mul_left
    (sig_pauliSign h 0 c (true, g + dz) s)).mul_left (sig_pauliSign h 1 c (false, g) s)

theorem plaqAdd3 (g dy dz g' : G) : g + dy + dz = g' + dy ↔ g + dz = g' := by
  rw [add_right_comm, add_left_inj]

theorem plaqSign_bond [DecidableEq G] (dy dz g : G) (e : Bond G) :
    plaqSign dy dz g e.2 (locA dy e) * plaqSign dy dz g e.2 (locB dz e) = 1 := by
  obtain ⟨g', c⟩ := e
  rcases fin3Cases c with rfl | rfl | rfl
  · simp only [plaqSign, locA_x, locB_x, pauliSign_ba, pauliSign_ab, pauliSign_same,
      pauliSign_cell (show (2 : Fin 3) ≠ 0 by simp), pauliSign_cell (show (1 : Fin 3) ≠ 0 by simp),
      one_mul, mul_one]
    split_ifs <;> norm_num
  · simp only [plaqSign, locA_y, locB_y, pauliSign_ba, pauliSign_ab, pauliSign_same,
      pauliSign_cell (show (2 : Fin 3) ≠ 1 by simp), pauliSign_cell (show (0 : Fin 3) ≠ 1 by simp),
      one_mul, mul_one, add_left_inj, plaqAdd3]
    split_ifs <;> norm_num
  · simp only [plaqSign, locA_z, locB_z, pauliSign_ba, pauliSign_ab, pauliSign_same,
      pauliSign_cell (show (0 : Fin 3) ≠ 2 by simp), pauliSign_cell (show (1 : Fin 3) ≠ 2 by simp),
      one_mul, mul_one, add_left_inj]
    split_ifs <;> norm_num

/-- The plaquette operator commutes with every bond term (no condition on the torus). -/
theorem plaqOp_comm_bond [DecidableEq G] (h : PauliFam X Z) (dy dz g : G) (e : Bond G) :
    Commute (plaqOp (sig X Z) dy dz g) (sig X Z e.2 (locA dy e) * sig X Z e.2 (locB dz e)) := by
  have hc := (plaqOp_sgnComm h dy dz g e.2 (locA dy e)).mul_right
    (plaqOp_sgnComm h dy dz g e.2 (locB dz e))
  rw [plaqSign_bond] at hc
  exact hc.commute

/-- Sorting the six factors: the three `B` corners first, then the three `A` corners. -/
theorem plaqOp_split (h : PauliFam X Z) (dy dz g : G) : plaqOp (sig X Z) dy dz g =
    (sig X Z 2 (true, g) * sig X Z 1 (true, g + dy + dz) * sig X Z 0 (true, g + dz)) *
      (sig X Z 0 (false, g + dy) * sig X Z 2 (false, g + dy + dz) * sig X Z 1 (false, g)) := by
  have h1 : Commute (sig X Z 0 (false, g + dy)) (sig X Z 1 (true, g + dy + dz)) :=
    (sig_comm_ba h 1 0 (g + dy + dz) (g + dy)).symm
  have h2 : Commute (sig X Z 2 (false, g + dy + dz)) (sig X Z 0 (true, g + dz)) :=
    (sig_comm_ba h 0 2 (g + dz) (g + dy + dz)).symm
  have h3 : Commute (sig X Z 0 (false, g + dy)) (sig X Z 0 (true, g + dz)) :=
    (sig_comm_ba h 0 0 (g + dz) (g + dy)).symm
  unfold plaqOp
  rw [h1.right_comm, h2.right_comm, h3.right_comm]
  simp only [mul_assoc]

/-- The plaquette operator is the ordered product of the six bond terms around its hexagon. -/
theorem plaqOp_eq_bonds (h : PauliFam X Z) (dy dz g : G) (hyz : dy + dz ≠ 0) :
    plaqOp (sig X Z) dy dz g =
      ((hexagon dy dz g).map
        (fun e => sig X Z e.2 (locA dy e) * sig X Z e.2 (locB dz e))).prod := by
  have hs := spinProdSplitRev ((hexagon dy dz g).map
      (fun e => ((sig X Z e.2 (locA dy e), sig X Z e.2 (locB dz e)) : Op V × Op V)))
    (by
      intro p hp q hq
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp hq
      exact sig_comm_of_ne h (by simp [locA, locB]) _ _)
  have hc : Commute (sig X Z 1 ((true, g + dy + dz) : Site G)) (sig X Z 0 (true, g)) :=
    sig_comm_of_ne h (by simpa [add_assoc] using hyz) 1 0
  simp only [hexagon, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    locA_x, locA_y, locA_z, locB_x, locB_y, locB_z] at hs ⊢
  rw [hs, add_right_comm g dz dy, sigTripleB h hc, sigTripleA h, plaqOp_split h dy dz g,
    smul_mul_assoc, mul_neg, mul_smul_comm, smul_neg, smul_smul, Complex.I_mul_I, neg_smul,
    one_smul, neg_neg]

/-- Plaquette operators commute with each other. -/
theorem plaqOp_comm [DecidableEq G] (h : PauliFam X Z) (dy dz g g' : G) (hyz : dy + dz ≠ 0) :
    Commute (plaqOp (sig X Z) dy dz g) (plaqOp (sig X Z) dy dz g') := by
  rw [plaqOp_eq_bonds h dy dz g' hyz]
  apply Commute.list_prod_right
  intro K hK
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hK
  exact plaqOp_comm_bond h dy dz g e

/-- A plaquette operator on six distinct corners squares to one. -/
theorem plaqOp_sq (h : PauliFam X Z) (dy dz g : G) (hy : dy ≠ 0) (hz : dz ≠ 0)
    (hyz : dy + dz ≠ 0) : plaqOp (sig X Z) dy dz g * plaqOp (sig X Z) dy dz g = 1 := by
  have b02 : ((true, g) : Site G) ≠ (true, g + dy + dz) := by simpa [add_assoc] using hyz
  have b01 : ((true, g) : Site G) ≠ (true, g + dz) := by simpa using hz
  have b21 : ((true, g + dy + dz) : Site G) ≠ (true, g + dz) := by simpa [add_assoc] using hy
  have a12 : ((false, g + dy) : Site G) ≠ (false, g + dy + dz) := by simpa using hz
  have a10 : ((false, g + dy) : Site G) ≠ (false, g) := by simpa using hy
  have a20 : ((false, g + dy + dz) : Site G) ≠ (false, g) := by simpa [add_assoc] using hyz
  have hB : (sig X Z 2 (true, g) * sig X Z 1 (true, g + dy + dz) * sig X Z 0 (true, g + dz)) *
      (sig X Z 2 (true, g) * sig X Z 1 (true, g + dy + dz) * sig X Z 0 (true, g + dz)) = 1 :=
    spinSqMul (spinSqMul (sig_sq h 2 _) (sig_sq h 1 _) (sig_comm_of_ne h b02 2 1)) (sig_sq h 0 _)
      ((sig_comm_of_ne h b01 2 0).mul_left (sig_comm_of_ne h b21 1 0))
  have hA : (sig X Z 0 (false, g + dy) * sig X Z 2 (false, g + dy + dz) * sig X Z 1 (false, g)) *
      (sig X Z 0 (false, g + dy) * sig X Z 2 (false, g + dy + dz) * sig X Z 1 (false, g)) = 1 :=
    spinSqMul (spinSqMul (sig_sq h 0 _) (sig_sq h 2 _) (sig_comm_of_ne h a12 0 2)) (sig_sq h 1 _)
      ((sig_comm_of_ne h a10 0 1).mul_left (sig_comm_of_ne h a20 2 1))
  have cB : ∀ (c : Fin 3) (s : G), Commute (sig X Z c (true, s))
      (sig X Z 0 (false, g + dy) * sig X Z 2 (false, g + dy + dz) * sig X Z 1 (false, g)) :=
    fun c s => ((sig_comm_ba h c 0 s (g + dy)).mul_right
      (sig_comm_ba h c 2 s (g + dy + dz))).mul_right (sig_comm_ba h c 1 s g)
  have hAB : Commute
      (sig X Z 2 (true, g) * sig X Z 1 (true, g + dy + dz) * sig X Z 0 (true, g + dz))
      (sig X Z 0 (false, g + dy) * sig X Z 2 (false, g + dy + dz) * sig X Z 1 (false, g)) :=
    ((cB 2 g).mul_left (cB 1 (g + dy + dz))).mul_left (cB 0 (g + dz))
  rw [plaqOp_split h dy dz g, hAB.symm.mul_mul_mul_comm, hB, hA, one_mul]

end Plaquette

/-! ### The spin operators of the model are a Pauli family -/

section SpinPauli

variable {ι : Type} [DecidableEq ι]

theorem pauliFam_spin : PauliFam (sx : ι → Op (Fock ι)) sz :=
  ⟨sx_sq, sz_sq, sx_sz_anti, sx_comm, sz_comm, fun _ _ h => sx_sz_comm h⟩

theorem sigma_eq_sig (c : Fin 3) (j : ι) : sigma c j = sig sx sz c j := rfl

theorem sigma_zero (j : ι) : sigma 0 j = sx j := rfl

theorem sigma_one (j : ι) : sigma 1 j = sy j := rfl

theorem sigma_two (j : ι) : sigma 2 j = sz j := rfl

theorem sy_sq (j : ι) : sy j * sy j = 1 := pairSquare (sx_sq j) (sz_sq j) (sx_sz_anti j)

theorem sx_sy_anti (j : ι) : anti (sx j) (sy j) := pairAnti (sx_sz_anti j)

theorem sz_sy_anti (j : ι) : anti (sz j) (sy j) := pairAntiRight (sx_sz_anti j)

theorem sx_mul_sy (j : ι) : sx j * sy j = Complex.I • sz j := pairMulLeft (sx_sq j)

theorem sy_mul_sz (j : ι) : sy j * sz j = Complex.I • sx j := pairMulRight (sz_sq j)

theorem sz_mul_sx (j : ι) : sz j * sx j = Complex.I • sy j := pairMulSwap (sx_sz_anti j)

theorem sigma_sq (c : Fin 3) (j : ι) : sigma c j * sigma c j = 1 := sig_sq pauliFam_spin c j

theorem sigma_comm_of_ne {s t : ι} (h : s ≠ t) (c d : Fin 3) : Commute (sigma c s) (sigma d t) :=
  sig_comm_of_ne pauliFam_spin h c d

theorem sigma_anti_of_ne {c d : Fin 3} (h : c ≠ d) (j : ι) : anti (sigma c j) (sigma d j) :=
  sig_anti_of_ne pauliFam_spin h j

end SpinPauli

/-! ### Kitaev's plaquette operators are conserved, commute and square to one -/

section PlaquetteSpin

variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem plaquette_eq_plaqOp (dy dz g : G) :
    plaquette dy dz g = plaqOp (sig sx sz) dy dz g := rfl

/-- The plaquette operator commutes with every bond term (no condition on the torus). -/
theorem plaquette_comm_bond (dy dz g : G) (e : Bond G) :
    Commute (plaquette dy dz g) (sigma e.2 (locA dy e) * sigma e.2 (locB dz e)) :=
  plaqOp_comm_bond pauliFam_spin dy dz g e

/-- **The plaquette operators are conserved**: each commutes with Kitaev's Hamiltonian, on every
torus and for all couplings. -/
theorem plaquette_comm_spinH [Fintype G] (dy dz g : G) (x y z : ℝ) :
    Commute (plaquette dy dz g) (spinH dy dz x y z) :=
  bondHam_comm fun e => plaquette_comm_bond dy dz g e

/-- The plaquette operator is the ordered product of the six bond terms around its hexagon. -/
theorem plaquette_eq_bonds (dy dz g : G) (hyz : dy + dz ≠ 0) :
    plaquette dy dz g =
      ((hexagon dy dz g).map (fun e => sigma e.2 (locA dy e) * sigma e.2 (locB dz e))).prod :=
  plaqOp_eq_bonds pauliFam_spin dy dz g hyz

/-- **Plaquette operators commute with each other.** -/
theorem plaquette_comm (dy dz g g' : G) (hyz : dy + dz ≠ 0) :
    Commute (plaquette dy dz g) (plaquette dy dz g') :=
  plaqOp_comm pauliFam_spin dy dz g g' hyz

/-- **A plaquette operator on six distinct corners squares to one.** -/
theorem plaquette_sq (dy dz g : G) (hy : dy ≠ 0) (hz : dz ≠ 0) (hyz : dy + dz ≠ 0) :
    plaquette dy dz g * plaquette dy dz g = 1 :=
  plaqOp_sq pauliFam_spin dy dz g hy hz hyz

end PlaquetteSpin

end PartP

section PartB1

open Matrix

/-! ## 8. A concrete four-Majorana system on spin bits and gauge bits

Every site carries two bits: a spin bit (`Sum.inl v`) and a gauge bit (`Sum.inr v`). The sites are
enumerated; the string operator of a site multiplies by the signs of the gauge bits of the earlier
sites. The gauge Majoranas of a site are the string times `X` or `Y` of its gauge bit (a
Jordan-Wigner family), and Kitaev's four Majoranas are `c = string * Y` and
`b^k = string * X * sigma^k` with `sigma^k` on the spin bit. They obey the Clifford relations, and
the space has the dimension that package 6 asks for, so every theorem of that package applies to
this system. -/

section SignCalculus

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem anti.smul_right {A B : Op V} (h : anti A B) (c : ℂ) : anti A (c • B) := by
  have e : A * B = -(B * A) := h
  unfold anti
  rw [mul_smul_comm, smul_mul_assoc, e, smul_neg]

theorem sgnOfComm {A B : Op V} (h : Commute A B) : sgnComm 1 A B := by
  unfold sgnComm
  rw [one_smul]
  exact h.eq

theorem sgnOfAnti {A B : Op V} (h : anti A B) : sgnComm (-1) A B := by
  unfold sgnComm
  rw [neg_smul, one_smul]
  exact h

/-- An operator commuting with `A` and `B` commutes with `i A B`. -/
theorem commPair {S A B : Op V} (h1 : Commute S A) (h2 : Commute S B) : Commute S (pairOp A B) :=
  (h1.mul_right h2).smul_right Complex.I

/-- A string that squares to one and commutes with `A` drops out of `(S A) (S (i A B))`, which is
`i B` when `A` squares to one. -/
theorem strPauliMul {S A B : Op V} (hS : S * S = 1) (hc : Commute A S) (ha : A * A = 1) :
    S * A * (S * pairOp A B) = Complex.I • B := by
  rw [hc.mul_mul_mul_comm, hS, one_mul, pairMulLeft ha]

/-- Two products anticommute when the four pairwise exchange signs multiply to `-1`. -/
theorem antiMul4 {A1 A2 B1 B2 : Op V} {e11 e12 e21 e22 : ℂ} (s11 : sgnComm e11 A1 B1)
    (s12 : sgnComm e12 A1 B2) (s21 : sgnComm e21 A2 B1) (s22 : sgnComm e22 A2 B2)
    (he : e11 * e12 * (e21 * e22) = -1) : anti (A1 * A2) (B1 * B2) := by
  have h := (s11.mul_right s12).mul_left (s21.mul_right s22)
  unfold sgnComm at h
  rw [he, neg_smul, one_smul] at h
  exact h

end SignCalculus

/-! ### Diagonal sign operators -/

section Diagonal

variable {κ : Type}

/-- Multiplication by a real function of the configuration (a diagonal operator). -/
def diagOp (q : (κ → Bool) → ℝ) : Op (Fock κ) where
  toFun f t := (q t : ℂ) * f t
  map_add' f g := by ext1 t; simp [mul_add]
  map_smul' c f := by ext1 t; simp [mul_left_comm]

theorem diagOp_apply (q : (κ → Bool) → ℝ) (f : Fock κ) (t : κ → Bool) :
    diagOp q f t = (q t : ℂ) * f t := rfl

theorem diagOp_sq {q : (κ → Bool) → ℝ} (h : ∀ t, q t * q t = 1) : diagOp q * diagOp q = 1 := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change (q t : ℂ) * ((q t : ℂ) * f t) = f t
  rw [← mul_assoc, ← Complex.ofReal_mul, h, Complex.ofReal_one, one_mul]

theorem diagOp_comm (q r : (κ → Bool) → ℝ) : Commute (diagOp q) (diagOp r) := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change (q t : ℂ) * ((r t : ℂ) * f t) = (r t : ℂ) * ((q t : ℂ) * f t)
  ring

theorem diagOp_sz (q : (κ → Bool) → ℝ) (j : κ) : Commute (diagOp q) (sz j) := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change (q t : ℂ) * ((phase (t j) : ℂ) * f t) = (phase (t j) : ℂ) * ((q t : ℂ) * f t)
  ring

theorem diagOp_sx_comm [DecidableEq κ] {q : (κ → Bool) → ℝ} {j : κ}
    (h : ∀ t, q (bitFlip j t) = q t) : Commute (diagOp q) (sx j) := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change (q t : ℂ) * f (bitFlip j t) = (q (bitFlip j t) : ℂ) * f (bitFlip j t)
  rw [h]

theorem diagOp_sx_anti [DecidableEq κ] {q : (κ → Bool) → ℝ} {j : κ}
    (h : ∀ t, q (bitFlip j t) = -q t) : anti (diagOp q) (sx j) := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change (q t : ℂ) * f (bitFlip j t) = -((q (bitFlip j t) : ℂ) * f (bitFlip j t))
  rw [h, Complex.ofReal_neg, neg_mul, neg_neg]

end Diagonal

/-! ### The Jordan-Wigner family on the gauge bits -/

section JordanWigner

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An enumeration of the sites. -/
def siteRank (v : ι) : ℕ := (Fintype.equivFin ι v).val

omit [DecidableEq ι] in
theorem siteRank_inj {v w : ι} (h : siteRank v = siteRank w) : v = w :=
  (Fintype.equivFin ι).injective (Fin.ext h)

/-- The string sign of site `v`: the product of the gauge-bit signs of the sites of smaller rank. -/
def jwSign (v : ι) (t : ι ⊕ ι → Bool) : ℝ :=
  ∏ w ∈ Finset.univ.filter (fun w => siteRank w < siteRank v), phase (t (Sum.inr w))

omit [DecidableEq ι] in
theorem jwSign_sq (v : ι) (t : ι ⊕ ι → Bool) : jwSign v t * jwSign v t = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun w _ => phaseSq _

theorem jwSign_flip_spin (v u : ι) (t : ι ⊕ ι → Bool) :
    jwSign v (bitFlip (Sum.inl u) t) = jwSign v t := by
  unfold jwSign
  refine Finset.prod_congr rfl fun w _ => ?_
  simp [bitFlip]

theorem jwSign_flip_gauge (v w0 : ι) (t : ι ⊕ ι → Bool) :
    jwSign v (bitFlip (Sum.inr w0) t) =
      (if siteRank w0 < siteRank v then -1 else 1) * jwSign v t := by
  have h : ∀ w : ι, phase (bitFlip (Sum.inr w0) t (Sum.inr w)) =
      (if w0 = w then (-1 : ℝ) else 1) * phase (t (Sum.inr w)) := by
    intro w
    by_cases e : w0 = w
    · subst e
      simp [bitFlip]
    · simp [bitFlip, e, Ne.symm e]
  unfold jwSign
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- The string operator of site `v`. -/
def strOp (v : ι) : Op (Fock (ι ⊕ ι)) := diagOp (jwSign v)

omit [DecidableEq ι] in
theorem strOp_sq (v : ι) : strOp v * strOp v = 1 := diagOp_sq (jwSign_sq v)

omit [DecidableEq ι] in
theorem strOp_comm (v w : ι) : Commute (strOp v) (strOp w) := diagOp_comm _ _

omit [DecidableEq ι] in
theorem strOp_sz (v : ι) (j : ι ⊕ ι) : Commute (strOp v) (sz j) := diagOp_sz _ j

theorem strOp_sx_spin (v u : ι) : Commute (strOp v) (sx (Sum.inl u)) :=
  diagOp_sx_comm (jwSign_flip_spin v u)

/-- The string operators commute with every spin-bit operator. -/
theorem strOp_sig_spin (v u : ι) (c : Fin 3) :
    Commute (strOp v) (sig sx sz c (Sum.inl u)) := by
  rcases fin3Cases c with rfl | rfl | rfl
  · exact strOp_sx_spin v u
  · exact commPair (strOp_sx_spin v u) (strOp_sz v _)
  · exact strOp_sz v _

/-- The gauge-bit operator of kind `b` at site `w`: `X` for `false`, `Y = i X Z` for `true`. -/
def gaugeP (b : Bool) (w : ι) : Op (Fock (ι ⊕ ι)) := sig sx sz (if b then 1 else 0) (Sum.inr w)

omit [Fintype ι] in
theorem gaugeP_sq (b : Bool) (w : ι) : gaugeP b w * gaugeP b w = 1 := sig_sq pauliFam_spin _ _

omit [Fintype ι] in
theorem gaugeP_comm (b b' : Bool) {v w : ι} (h : v ≠ w) : Commute (gaugeP b v) (gaugeP b' w) :=
  sig_comm_of_ne pauliFam_spin (fun e => h (Sum.inr.inj e)) _ _

omit [Fintype ι] in
theorem gaugeP_anti {b b' : Bool} (h : b ≠ b') (v : ι) : anti (gaugeP b v) (gaugeP b' v) := by
  cases b <;> cases b'
  · exact absurd rfl h
  · exact sig_anti_of_ne pauliFam_spin (by simp) (Sum.inr v)
  · exact sig_anti_of_ne pauliFam_spin (by simp) (Sum.inr v)
  · exact absurd rfl h

theorem strOp_gaugeP_comm {v w : ι} (h : ¬ siteRank w < siteRank v) (b : Bool) :
    Commute (strOp v) (gaugeP b w) := by
  have hx : Commute (strOp v) (sx (Sum.inr w)) :=
    diagOp_sx_comm fun t => by rw [jwSign_flip_gauge, if_neg h, one_mul]
  cases b
  · exact hx
  · exact commPair hx (strOp_sz v _)

theorem strOp_gaugeP_anti {v w : ι} (h : siteRank w < siteRank v) (b : Bool) :
    anti (strOp v) (gaugeP b w) := by
  have hx : anti (strOp v) (sx (Sum.inr w)) :=
    diagOp_sx_anti fun t => by rw [jwSign_flip_gauge, if_pos h, neg_one_mul]
  cases b
  · exact hx
  · exact (hx.pass (strOp_sz v _)).smul_right Complex.I

/-- The gauge Majorana of kind `b` at site `v`: the string times the gauge-bit operator. -/
def gM (b : Bool) (v : ι) : Op (Fock (ι ⊕ ι)) := strOp v * gaugeP b v

theorem gM_sq (b : Bool) (v : ι) : gM b v * gM b v = 1 :=
  spinSqMul (strOp_sq v) (gaugeP_sq b v) (strOp_gaugeP_comm (lt_irrefl _) b)

/-- **The gauge Majoranas are a Clifford family**: different ones anticommute. -/
theorem gM_anti {b b' : Bool} {v w : ι} (h : (b, v) ≠ (b', w)) : anti (gM b v) (gM b' w) := by
  by_cases hvw : v = w
  · subst hvw
    have hb : b ≠ b' := fun e => h (by rw [e])
    exact antiMul4 (sgnOfComm (Commute.refl (strOp v)))
      (sgnOfComm (strOp_gaugeP_comm (lt_irrefl _) b'))
      (sgnOfComm (strOp_gaugeP_comm (lt_irrefl _) b).symm) (sgnOfAnti (gaugeP_anti hb v))
      (by norm_num)
  · have hr : siteRank v ≠ siteRank w := fun e => hvw (siteRank_inj e)
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact antiMul4 (sgnOfComm (strOp_comm v w))
        (sgnOfComm (strOp_gaugeP_comm (not_lt.mpr hlt.le) b'))
        (sgnOfAnti (strOp_gaugeP_anti hlt b).symm) (sgnOfComm (gaugeP_comm b b' hvw))
        (by norm_num)
    · exact antiMul4 (sgnOfComm (strOp_comm v w))
        (sgnOfAnti (strOp_gaugeP_anti hgt b'))
        (sgnOfComm (strOp_gaugeP_comm (not_lt.mpr hgt.le) b).symm)
        (sgnOfComm (gaugeP_comm b b' hvw)) (by norm_num)

/-- The gauge Majoranas commute with every spin-bit operator. -/
theorem gM_comm_spin (b : Bool) (v u : ι) (k : Fin 3) :
    Commute (gM b v) (sig sx sz k (Sum.inl u)) :=
  (strOp_sig_spin v u k).mul_left (sig_comm_of_ne pauliFam_spin (by simp) _ k)

theorem gM_false_mul_true (v : ι) :
    gM false v * gM true v = Complex.I • sig sx sz 2 (Sum.inr v) :=
  strPauliMul (strOp_sq v) (strOp_gaugeP_comm (lt_irrefl _) false).symm (gaugeP_sq false v)

end JordanWigner

/-! ### Kitaev's four Majoranas per site -/

section MajoranaSystem

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The bond Majorana of type `k` at the site `v`: `string * X` of the gauge bit times the spin
operator `sigma^k` of the spin bit. -/
def majB (v : Site G) (k : Fin 3) : Op (Fock (Site G ⊕ Site G)) :=
  gM false v * sig sx sz k (Sum.inl v)

/-- The concrete four-Majorana system: at the site `v = (sublattice, cell)` the matter Majorana
(index `0`) is the gauge Majorana `string * Y`, and the bond Majorana of type `k` (index `k + 1`)
is `string * X` times the spin operator `sigma^k` of the spin bit. -/
def maj : System G (Fock (Site G ⊕ Site G)) := fun i =>
  Fin.cases (motive := fun _ => Op (Fock (Site G ⊕ Site G))) (gM true (i.1, i.2.1))
    (majB (i.1, i.2.1)) i.2.2

theorem maj_at_zero (b : Bool) (g : G) : maj (b, g, 0) = gM true (b, g) := rfl

theorem maj_at_succ (b : Bool) (g : G) (k : Fin 3) : maj (b, g, k.succ) = majB (b, g) k :=
  Fin.cases_succ k

omit [Fintype G] [DecidableEq G] in
theorem site_ne_of {b1 b2 : Bool} {g1 g2 : G} {c : Fin 4}
    (h : ((b1, g1, c) : Bool × Orb G) ≠ (b2, g2, c)) : ((b1, g1) : Site G) ≠ (b2, g2) := by
  intro e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact h rfl

/-- **The concrete system obeys the Clifford relations.** -/
theorem majCAR : CAR (maj (G := G)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, g, c⟩
    cases c using Fin.cases with
    | zero =>
      rw [maj_at_zero]
      exact gM_sq true (b, g)
    | succ k =>
      rw [maj_at_succ]
      exact spinSqMul (gM_sq false (b, g)) (sig_sq pauliFam_spin k _)
        (gM_comm_spin false (b, g) (b, g) k)
  · rintro ⟨b1, g1, c1⟩ ⟨b2, g2, c2⟩ hij
    cases c1 using Fin.cases with
    | zero =>
      cases c2 using Fin.cases with
      | zero =>
        rw [maj_at_zero, maj_at_zero]
        exact gM_anti fun e => site_ne_of hij (Prod.mk.inj e).2
      | succ l =>
        rw [maj_at_zero, maj_at_succ]
        exact (gM_anti (by simp)).pass (gM_comm_spin true (b1, g1) (b2, g2) l)
    | succ k =>
      cases c2 using Fin.cases with
      | zero =>
        rw [maj_at_succ, maj_at_zero]
        exact ((gM_anti (by simp)).pass (gM_comm_spin true (b2, g2) (b1, g1) k)).symm
      | succ l =>
        rw [maj_at_succ, maj_at_succ]
        by_cases hvw : ((b1, g1) : Site G) = (b2, g2)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvw
          have hkl : k ≠ l := fun e => hij (by rw [e])
          exact antiMul4 (sgnOfComm (Commute.refl (gM false (b1, g1))))
            (sgnOfComm (gM_comm_spin false (b1, g1) (b1, g1) l))
            (sgnOfComm (gM_comm_spin false (b1, g1) (b1, g1) k).symm)
            (sgnOfAnti (sig_anti_of_ne pauliFam_spin hkl _)) (by norm_num)
        · exact antiMul4 (sgnOfAnti (gM_anti fun e => hvw (Prod.mk.inj e).2))
            (sgnOfComm (gM_comm_spin false (b1, g1) (b2, g2) l))
            (sgnOfComm (gM_comm_spin false (b2, g2) (b1, g1) k).symm)
            (sgnOfComm (sig_comm_of_ne pauliFam_spin (fun e => hvw (Sum.inl.inj e)) k l))
            (by norm_num)

/-- **The space of the concrete system has the dimension of four Majoranas per site.** -/
theorem majDim :
    Module.finrank ℂ (Fock (Site G ⊕ Site G)) = Fintype.card (Orb G → Bool) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fun]
  congr 1
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

end MajoranaSystem

end PartB1

section PartB2

open Matrix

/-! ## 9. The spin model is the constrained part of the Majorana system

`emb` places a spin state on the configurations whose gauge bits are all down. Its range is exactly
the set of states on which every site constraint `D = b^x b^y b^z c` reads `1`. On that range the
Majorana expression `i b^k c` acts as the spin operator `sigma^k`, the Majorana Hamiltonian acts as
Kitaev's spin Hamiltonian, and the product of the six bond operators around a hexagon acts as the
six-spin plaquette operator, with sign `+1`. So the energies of the constrained Majorana system are
exactly the energies of the spin model, and the fluxes of the two descriptions agree. -/

/-! ### Operator identities for one site, one bond and one hexagon -/

section MjAlgebra

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The product of the four Majoranas `γ s₀`, `γ s₁`, `γ s₂`, `η` of a site is minus the gauge
`z`. -/
theorem mjConstraintOp {γ η s0 s1 s2 Zg : Op V} (hγ : γ * γ = 1) (h0 : Commute s0 γ)
    (h2 : Commute s2 γ) (hp : γ * η = Complex.I • Zg) (h01 : s0 * s1 = Complex.I • s2)
    (h22 : s2 * s2 = 1) : γ * s0 * (γ * s1) * (γ * s2 * η) = -Zg := by
  rw [h0.mul_mul_mul_comm, hγ, one_mul, ← h2.eq, mul_assoc s2, hp, mul_smul_comm, h01,
    smul_mul_assoc, mul_smul_comm, ← mul_assoc, h22, one_mul, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul]

/-- The site constraint reads `1` on `w` exactly when the gauge `z` reads `-1` on `w`. -/
theorem mjConstraintEig {γ η s0 s1 s2 Zg : Op V} (hγ : γ * γ = 1) (h0 : Commute s0 γ)
    (h2 : Commute s2 γ) (hp : γ * η = Complex.I • Zg) (h01 : s0 * s1 = Complex.I • s2)
    (h22 : s2 * s2 = 1) (w : V) :
    eig (γ * s0 * (γ * s1) * (γ * s2 * η)) 1 w ↔ Zg w = -w := by
  rw [mjConstraintOp hγ h0 h2 hp h01 h22, eig, one_smul, LinearMap.neg_apply, neg_eq_iff_eq_neg]

/-- The spin operator `i b c` of a site: minus the gauge `z` times the spin part of `b`. -/
theorem mjPauliOp {γ η s Zg : Op V} (hc : Commute s η) (hp : γ * η = Complex.I • Zg) :
    pairOp (γ * s) η = -(Zg * s) := by
  unfold pairOp
  rw [mul_assoc, hc.eq, ← mul_assoc, hp, smul_mul_assoc, smul_smul, Complex.I_mul_I, neg_smul,
    one_smul]

/-- A bond operator `i b_A b_B` is its gauge part times its spin part. -/
theorem mjLinkOp {γA γB sA sB : Op V} (hc : Commute sA γB) :
    pairOp (γA * sA) (γB * sB) = pairOp γA γB * (sA * sB) := by
  unfold pairOp
  rw [hc.mul_mul_mul_comm, smul_mul_assoc]

theorem mjCommPair {T A B : Op V} (ha : Commute T A) (hb : Commute T B) :
    Commute T (pairOp A B) :=
  (ha.mul_right hb).smul_right Complex.I

theorem mjCommPairPair {s s' γ γ' : Op V} (h1 : Commute s γ) (h2 : Commute s γ')
    (h3 : Commute s' γ) (h4 : Commute s' γ') : Commute (s * s') (pairOp γ γ') :=
  (mjCommPair h1 h2).mul_left (mjCommPair h3 h4)

/-- Two bond factors that share their first Majorana multiply to the product of the other two. -/
theorem mjPairPair {A B C : Op V} (ha : A * A = 1) (hab : anti A B) :
    pairOp A B * pairOp A C = B * C := by
  have e : B * A = -(A * B) := hab.symm
  unfold pairOp
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, mul_assoc, ← mul_assoc B, e,
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ha, one_mul, neg_smul, one_smul, neg_neg]

theorem mjTriple {P Q R : Op V} (hp : P * P = 1) (hq : Q * Q = 1) (hr : R * R = 1) :
    P * Q * (Q * R * (R * P)) = 1 := by
  rw [mul_assoc Q R, ← mul_assoc R R, hr, one_mul, mul_assoc P Q, ← mul_assoc Q Q, hq, one_mul,
    hp]

/-- The six gauge bond factors around a hexagon multiply to one: every Majorana occurs twice. -/
theorem mjHexSix {a1 a2 a3 b1 b2 b3 : Op V} (h1 : a1 * a1 = 1) (h2 : a2 * a2 = 1)
    (h3 : a3 * a3 = 1) (g1 : b1 * b1 = 1) (g2 : b2 * b2 = 1) (g3 : b3 * b3 = 1)
    (k1 : anti a1 b1) (k2 : anti a2 b2) (k3 : anti a3 b3) :
    pairOp a1 b1 * (pairOp a1 b2 * (pairOp a2 b2 * (pairOp a2 b3 *
      (pairOp a3 b3 * pairOp a3 b1)))) = 1 := by
  rw [← mul_assoc, mjPairPair h1 k1, ← mul_assoc (pairOp a2 b2), mjPairPair h2 k2,
    mjPairPair h3 k3]
  exact mjTriple g1 g2 g3

/-- A product of two-factor terms splits when every second factor commutes with every first
factor. -/
theorem mjProdSplit {β : Type} (u K : β → Op V) (l : List β)
    (h : ∀ e ∈ l, ∀ f ∈ l, Commute (K e) (u f)) :
    (l.map fun e => u e * K e).prod = (l.map u).prod * (l.map K).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have hc : Commute (K e) (l.map u).prod := by
      apply Commute.list_prod_right
      intro A hA
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hA
      exact h e (by simp) f (by simp [hf])
    simp only [List.map_cons, List.prod_cons]
    rw [ih (fun a ha b hb => h a (by simp [ha]) b (by simp [hb])), mul_assoc (u e),
      ← mul_assoc (K e), hc.eq]
    simp only [mul_assoc]

end MjAlgebra

/-! ### Operators that act on the image of a linear map as given operators act before it -/

/-- Linear maps between two complex spaces. -/
abbrev mjHom (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :=
  V →ₗ[ℂ] W

section MjTransfer

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `B` acts on the image of `T` as `A` acts before `T`. -/
def mjLifts (T : mjHom V W) (B : Op W) (A : Op V) : Prop := ∀ v, B (T v) = T (A v)

/-- `Z` reads `-1` on the image of `T`. -/
def mjFlips (T : mjHom V W) (Z : Op W) : Prop := ∀ v, Z (T v) = -(T v)

theorem mjLifts.mul {T : mjHom V W} {B B' : Op W} {A A' : Op V} (h : mjLifts T B A)
    (h' : mjLifts T B' A') : mjLifts T (B * B') (A * A') := by
  intro v
  rw [Module.End.mul_apply, Module.End.mul_apply, h' v, h (A' v)]

theorem mjLifts.neg {T : mjHom V W} {B : Op W} {A : Op V} (h : mjLifts T B A) :
    mjLifts T (-B) (-A) := by
  intro v
  rw [LinearMap.neg_apply, LinearMap.neg_apply, h v, map_neg]

theorem mjLifts.csmul {T : mjHom V W} {B : Op W} {A : Op V} (h : mjLifts T B A) (c : ℂ) :
    mjLifts T (c • B) (c • A) := by
  intro v
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h v, T.map_smul]

theorem mjLifts.pair {T : mjHom V W} {B B' : Op W} {A A' : Op V} (h : mjLifts T B A)
    (h' : mjLifts T B' A') : mjLifts T (pairOp B B') (pairOp A A') :=
  (h.mul h').csmul Complex.I

/-- A real weight on the image side is the same weight, read as a complex number, before `T`. -/
theorem mjLifts.rsmul {T : mjHom V W} {B : Op W} {A : Op V} (h : mjLifts T B A) (r : ℝ) :
    mjLifts T (r • B) ((r : ℂ) • A) := by
  intro v
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h v, T.map_smul, Complex.coe_smul]

theorem mjLifts.sum {T : mjHom V W} {κ : Type} (s : Finset κ) {B : κ → Op W} {A : κ → Op V}
    (h : ∀ e ∈ s, mjLifts T (B e) (A e)) : mjLifts T (∑ e ∈ s, B e) (∑ e ∈ s, A e) := by
  intro v
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun e he => h e he v

theorem mjLifts.listProd {T : mjHom V W} {β : Type} (B : β → Op W) (A : β → Op V) (l : List β)
    (h : ∀ e ∈ l, mjLifts T (B e) (A e)) : mjLifts T (l.map B).prod (l.map A).prod := by
  induction l with
  | nil => exact fun _ => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h e (by simp)).mul (ih fun f hf => h f (by simp [hf]))

/-- A sum of weighted bond terms on the image side acts as the bond Hamiltonian before `T`. -/
theorem mjLifts.ham {T : mjHom V W} {κ : Type} [Fintype κ] (c : κ → ℝ) {P Q : κ → Op W}
    {A B : κ → Op V} (hP : ∀ e, mjLifts T (P e) (A e)) (hQ : ∀ e, mjLifts T (Q e) (B e)) :
    mjLifts T (∑ e, c e • -(P e * Q e)) (bondHam c A B) :=
  mjLifts.sum Finset.univ fun e _ => (((hP e).mul (hQ e)).neg).rsmul (c e)

/-- The spin operator `i b c` acts on the image as the spin part of `b` acts before `T`, when the
gauge `z` reads `-1` on the image. -/
theorem mjLifts.pauli {T : mjHom V W} {γ η s Zg : Op W} {A : Op V} (hc : Commute s η)
    (hp : γ * η = Complex.I • Zg) (hs : mjLifts T s A) (hz : mjFlips T Zg) :
    mjLifts T (pairOp (γ * s) η) A := by
  intro v
  rw [mjPauliOp hc hp, LinearMap.neg_apply, Module.End.mul_apply, hs v, hz (A v), neg_neg]

theorem mjLinReal (T : mjHom V W) (r : ℝ) (v : V) : T (r • v) = r • T v := by
  rw [← Complex.coe_smul, T.map_smul, Complex.coe_smul]

/-- Eigenvectors correspond under an injective map. -/
theorem mjLifts.eig_iff {T : mjHom V W} (hT : Function.Injective T) {B : Op W} {A : Op V}
    (h : mjLifts T B A) (s : ℝ) (v : V) : eig B s (T v) ↔ eig A s v := by
  unfold eig
  rw [h v, ← mjLinReal]
  exact hT.eq_iff

/-- The levels of `B` on the states selected by `P` are the levels of `A`, when `P` selects exactly
the image of the injective map `T`. -/
theorem mjLevels {T : mjHom V W} (hT : Function.Injective T) {B : Op W} {A : Op V}
    (h : mjLifts T B A) {P : W → Prop} (hP : ∀ w, P w ↔ ∃ v, T v = w) (E : ℝ) :
    (∃ w, w ≠ 0 ∧ P w ∧ eig B E w) ↔ ∃ v, v ≠ 0 ∧ eig A E v := by
  constructor
  · rintro ⟨w, hw, hp, he⟩
    obtain ⟨v, rfl⟩ := (hP w).1 hp
    exact ⟨v, fun e => hw (by rw [e, map_zero]), (h.eig_iff hT E v).1 he⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨T v, fun e => hv (hT (by rw [e, map_zero])), (hP _).2 ⟨v, rfl⟩,
      (h.eig_iff hT E v).2 he⟩

end MjTransfer

/-! ### The embedding of the spin space -/

section MjEmbedding

variable {ι : Type}

/-- The configuration with the given spin bits and every gauge bit down. -/
def mjGlue (s : ι → Bool) : ι ⊕ ι → Bool := Sum.elim s fun _ => true

/-- **The embedding of the spin space**: a spin state is placed on the configurations whose gauge
bits are all down. -/
def emb [Fintype ι] : mjHom (Fock ι) (Fock (ι ⊕ ι)) where
  toFun f t := if ∀ v, t (Sum.inr v) = true then f (fun v => t (Sum.inl v)) else 0
  map_add' f g := by
    funext t
    show (if ∀ v, t (Sum.inr v) = true then (f + g) (fun v => t (Sum.inl v)) else 0) =
      (if ∀ v, t (Sum.inr v) = true then f (fun v => t (Sum.inl v)) else 0) +
        (if ∀ v, t (Sum.inr v) = true then g (fun v => t (Sum.inl v)) else 0)
    by_cases h : ∀ v, t (Sum.inr v) = true
    · rw [if_pos h, if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  map_smul' c f := by
    funext t
    show (if ∀ v, t (Sum.inr v) = true then c * f (fun v => t (Sum.inl v)) else 0) =
      c * (if ∀ v, t (Sum.inr v) = true then f (fun v => t (Sum.inl v)) else 0)
    by_cases h : ∀ v, t (Sum.inr v) = true
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]

theorem emb_apply [Fintype ι] (f : Fock ι) (t : ι ⊕ ι → Bool) :
    emb f t = if ∀ v, t (Sum.inr v) = true then f (fun v => t (Sum.inl v)) else 0 := rfl

theorem emb_glue [Fintype ι] (f : Fock ι) (s : ι → Bool) : emb f (mjGlue s) = f s := by
  have hg : ∀ v : ι, mjGlue s (Sum.inr v) = true := fun _ => rfl
  rw [emb_apply, if_pos hg]
  rfl

/-- **The embedding is injective.** -/
theorem emb_injective [Fintype ι] :
    Function.Injective (emb : mjHom (Fock ι) (Fock (ι ⊕ ι))) := by
  intro f g h
  funext s
  have e := congrFun h (mjGlue s)
  rwa [emb_glue, emb_glue] at e

theorem mjFlip_gauge [DecidableEq ι] (v w : ι) (t : ι ⊕ ι → Bool) :
    bitFlip (Sum.inl v) t (Sum.inr w) = t (Sum.inr w) := by
  simp [bitFlip]

theorem mjFlip_spin [DecidableEq ι] (v : ι) (t : ι ⊕ ι → Bool) :
    (fun w => bitFlip (Sum.inl v) t (Sum.inl w)) = bitFlip v fun w => t (Sum.inl w) := by
  funext w
  simp [bitFlip]

/-- The flip of a spin bit acts on embedded states as the flip of the spin. -/
theorem emb_sx [Fintype ι] [DecidableEq ι] (v : ι) : mjLifts emb (sx (Sum.inl v)) (sx v) := by
  intro f
  funext t
  show emb f (bitFlip (Sum.inl v) t) = emb (sx v f) t
  rw [emb_apply, emb_apply]
  by_cases h : ∀ w, t (Sum.inr w) = true
  · have h' : ∀ w, bitFlip (Sum.inl v) t (Sum.inr w) = true := fun w => by
      rw [mjFlip_gauge]
      exact h w
    rw [if_pos h, if_pos h', mjFlip_spin]
    rfl
  · have h' : ¬ ∀ w, bitFlip (Sum.inl v) t (Sum.inr w) = true := fun k =>
      h fun w => by
        rw [← mjFlip_gauge v w t]
        exact k w
    rw [if_neg h, if_neg h']

/-- The sign of a spin bit acts on embedded states as the sign of the spin. -/
theorem emb_sz [Fintype ι] (v : ι) : mjLifts emb (sz (Sum.inl v)) (sz v) := by
  intro f
  funext t
  show (phase (t (Sum.inl v)) : ℂ) * emb f t = emb (sz v f) t
  rw [emb_apply, emb_apply]
  by_cases h : ∀ w, t (Sum.inr w) = true
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h, mul_zero]

/-- Every spin operator of a spin bit acts on embedded states as the spin operator of the spin. -/
theorem emb_sigma [Fintype ι] [DecidableEq ι] (k : Fin 3) (v : ι) :
    mjLifts emb (sig sx sz k (Sum.inl v)) (sigma k v) := by
  rcases fin3Cases k with rfl | rfl | rfl
  · exact emb_sx v
  · exact (emb_sx v).pair (emb_sz v)
  · exact emb_sz v

/-- On embedded states every gauge bit is down: its sign operator reads `-1`. -/
theorem emb_gauge [Fintype ι] (v : ι) : mjFlips emb (sz (Sum.inr v)) := by
  intro f
  funext t
  show (phase (t (Sum.inr v)) : ℂ) * emb f t = -(emb f t)
  rw [emb_apply]
  by_cases h : ∀ w, t (Sum.inr w) = true
  · rw [if_pos h, h v]
    simp [phase]
  · rw [if_neg h, mul_zero, neg_zero]

end MjEmbedding

/-! ### The constrained states, the spin operators and the Hamiltonian -/

section MjSpinModel

variable {G : Type} [Fintype G] [DecidableEq G]

theorem maj_matter (v : Site G) : localOp maj v 0 = gM true v := rfl

theorem maj_bond (v : Site G) (k : Fin 3) :
    localOp maj v k.succ = gM false v * sig sx sz k (Sum.inl v) :=
  maj_at_succ v.1 v.2 k

theorem maj_constraint (v : Site G) :
    constraint maj v =
      gM false v * sig sx sz 0 (Sum.inl v) * (gM false v * sig sx sz 1 (Sum.inl v)) *
        (gM false v * sig sx sz 2 (Sum.inl v) * gM true v) := by
  show localOp maj v (Fin.succ 0) * localOp maj v (Fin.succ 1) *
    (localOp maj v (Fin.succ 2) * localOp maj v 0) = _
  rw [maj_bond, maj_bond, maj_bond, maj_matter]

/-- The constraint of a site reads `1` on a state exactly when the gauge bit of the site is down
wherever the state does not vanish. -/
theorem maj_constraint_iff (v : Site G) (w : Fock (Site G ⊕ Site G)) :
    eig (constraint maj v) 1 w ↔ ∀ t, (phase (t (Sum.inr v)) : ℂ) * w t = -(w t) := by
  rw [maj_constraint]
  exact (mjConstraintEig (gM_sq false v) (gM_comm_spin false v v 0).symm
    (gM_comm_spin false v v 2).symm (gM_false_mul_true v)
    (sig_mul_01 pauliFam_spin (Sum.inl v)) (sig_sq pauliFam_spin 2 (Sum.inl v)) w).trans
    ⟨fun h t => congrFun h t, fun h => funext h⟩

/-- **The constrained states are exactly the embedded spin states**: every site constraint reads
`1` on `w` exactly when `w` is the embedding of a spin state. -/
theorem maj_physical (w : Fock (Site G ⊕ Site G)) :
    physical maj w ↔ ∃ f : Fock (Site G), emb f = w := by
  constructor
  · intro hp
    refine ⟨fun s => w (mjGlue s), ?_⟩
    funext t
    rw [emb_apply]
    by_cases h : ∀ v, t (Sum.inr v) = true
    · have e : mjGlue (fun v => t (Sum.inl v)) = t := by
        funext j
        cases j with
        | inl v => rfl
        | inr v => exact (h v).symm
      rw [if_pos h]
      show w (mjGlue fun v => t (Sum.inl v)) = w t
      rw [e]
    · obtain ⟨v, hv⟩ := not_forall.mp h
      have e := (maj_constraint_iff v w).1 (hp v) t
      have hf : t (Sum.inr v) = false := by simpa using hv
      have hp1 : phase false = 1 := rfl
      rw [hf, hp1, Complex.ofReal_one, one_mul] at e
      rw [if_neg h]
      linear_combination (-1 / 2 : ℂ) * e
  · rintro ⟨f, rfl⟩ v
    exact (maj_constraint_iff v (emb f)).2 fun t => congrFun (emb_gauge v f) t

/-- **On embedded states `i b^k c` acts as the spin operator `sigma^k`.** -/
theorem emb_pauli (v : Site G) (k : Fin 3) : mjLifts emb (pauli maj v k.succ) (sigma k v) := by
  have e : pauli maj v k.succ =
      pairOp (gM false v * sig sx sz k (Sum.inl v)) (gM true v) := by
    show pairOp (localOp maj v k.succ) (localOp maj v 0) = _
    rw [maj_bond, maj_matter]
  rw [e]
  exact mjLifts.pauli (gM_comm_spin true v v k).symm (gM_false_mul_true v) (emb_sigma k v)
    (emb_gauge v)

theorem emb_pauli_apply (v : Site G) (k : Fin 3) (f : Fock (Site G)) :
    pauli maj v k.succ (emb f) = emb (sigma k v f) :=
  emb_pauli v k f

variable [AddCommGroup G]

/-- **On embedded states the Majorana Hamiltonian acts as Kitaev's spin Hamiltonian.** -/
theorem emb_hamiltonian (dy dz : G) (x y z : ℝ) :
    mjLifts emb (hamiltonian dy dz maj x y z) (spinH dy dz x y z) :=
  mjLifts.ham (fun e : Bond G => couplings x y z e.2) (fun e => emb_pauli (locA dy e) e.2)
    fun e => emb_pauli (locB dz e) e.2

theorem emb_hamiltonian_apply (dy dz : G) (x y z : ℝ) (f : Fock (Site G)) :
    hamiltonian dy dz maj x y z (emb f) = emb (spinH dy dz x y z f) :=
  emb_hamiltonian dy dz x y z f

/-- **The energies of the constrained Majorana system are exactly the energies of the spin
model.** -/
theorem maj_levels (dy dz : G) (x y z E : ℝ) :
    physicalLevel dy dz maj x y z E ↔
      ∃ f : Fock (Site G), f ≠ 0 ∧ eig (spinH dy dz x y z) E f :=
  mjLevels emb_injective (emb_hamiltonian dy dz x y z) maj_physical E

end MjSpinModel

end PartB2

section PartB3

open Matrix

/-! ### The six-spin form of the flux -/

section MjFlux

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- A bond operator of the Majorana system is its gauge part times the spin bond term. -/
theorem maj_link (dy dz : G) (e : Bond G) :
    link dy dz maj e =
      pairOp (gM false (locA dy e)) (gM false (locB dz e)) *
        (sig sx sz e.2 (Sum.inl (locA dy e)) * sig sx sz e.2 (Sum.inl (locB dz e))) := by
  show pairOp (localOp maj (locA dy e) e.2.succ) (localOp maj (locB dz e) e.2.succ) = _
  rw [maj_bond, maj_bond]
  exact mjLinkOp (gM_comm_spin false (locB dz e) (locA dy e) e.2).symm

/-- The gauge parts of the six bond operators around a hexagon multiply to one (no condition on
the torus): every gauge Majorana of the hexagon occurs twice. -/
theorem maj_hexGauge (dy dz g : G) :
    ((hexagon dy dz g).map fun e =>
      pairOp (gM false (locA dy e)) (gM false (locB dz e))).prod = 1 := by
  have an : ∀ s t : G, anti (gM false ((false, s) : Site G)) (gM false ((true, t) : Site G)) :=
    fun s t => gM_anti (by simp)
  show pairOp (gM false ((false, g + dy) : Site G)) (gM false ((true, g) : Site G)) *
      (pairOp (gM false ((false, g + dy) : Site G)) (gM false ((true, g + dy + dz) : Site G)) *
        (pairOp (gM false ((false, g + dy + dz) : Site G))
            (gM false ((true, g + dy + dz) : Site G)) *
          (pairOp (gM false ((false, g + dz + dy) : Site G))
              (gM false ((true, g + dz) : Site G)) *
            (pairOp (gM false ((false, g) : Site G)) (gM false ((true, g + dz) : Site G)) *
              (pairOp (gM false ((false, g) : Site G)) (gM false ((true, g) : Site G)) *
                1))))) = 1
  rw [mul_one, add_right_comm g dz dy]
  exact mjHexSix (gM_sq false _) (gM_sq false _) (gM_sq false _) (gM_sq false _) (gM_sq false _)
    (gM_sq false _) (an _ _) (an _ _) (an _ _)

/-- **The product of the six bond operators around a hexagon is the product of the six spin bond
terms of the spin bits** (an identity of operators on the whole space, for every torus). -/
theorem maj_hexWord (dy dz g : G) :
    word (link dy dz maj) (hexagon dy dz g) =
      ((hexagon dy dz g).map fun e =>
        sig sx sz e.2 (Sum.inl (locA dy e)) * sig sx sz e.2 (Sum.inl (locB dz e))).prod := by
  have hl : link dy dz (maj (G := G)) = fun e =>
      pairOp (gM false (locA dy e)) (gM false (locB dz e)) *
        (sig sx sz e.2 (Sum.inl (locA dy e)) * sig sx sz e.2 (Sum.inl (locB dz e))) :=
    funext (maj_link dy dz)
  have hs : ((hexagon dy dz g).map fun e =>
        pairOp (gM false (locA dy e)) (gM false (locB dz e)) *
          (sig sx sz e.2 (Sum.inl (locA dy e)) * sig sx sz e.2 (Sum.inl (locB dz e)))).prod =
      ((hexagon dy dz g).map fun e =>
        pairOp (gM false (locA dy e)) (gM false (locB dz e))).prod *
      ((hexagon dy dz g).map fun e =>
        sig sx sz e.2 (Sum.inl (locA dy e)) * sig sx sz e.2 (Sum.inl (locB dz e))).prod :=
    mjProdSplit _ _ _ fun e _ f _ => mjCommPairPair
      (gM_comm_spin false (locA dy f) (locA dy e) e.2).symm
      (gM_comm_spin false (locB dz f) (locA dy e) e.2).symm
      (gM_comm_spin false (locA dy f) (locB dz e) e.2).symm
      (gM_comm_spin false (locB dz f) (locB dz e) e.2).symm
  rw [word, hl, hs, maj_hexGauge, one_mul]

/-- On embedded states the product of the six bond operators around a hexagon acts as the product
of the six spin bond terms (for every torus). -/
theorem emb_hexWord (dy dz g : G) :
    mjLifts emb (word (link dy dz maj) (hexagon dy dz g))
      ((hexagon dy dz g).map fun e => sigma e.2 (locA dy e) * sigma e.2 (locB dz e)).prod := by
  rw [maj_hexWord]
  exact mjLifts.listProd _ _ _ fun e _ =>
    (emb_sigma e.2 (locA dy e)).mul (emb_sigma e.2 (locB dz e))

/-- **The six-spin form of the flux.** On embedded states the product of the six bond operators
around a hexagon acts as Kitaev's six-spin plaquette operator, with sign `+1`. -/
theorem emb_plaquette (dy dz g : G) (hyz : dy + dz ≠ 0) :
    mjLifts emb (word (link dy dz maj) (hexagon dy dz g)) (plaquette dy dz g) := by
  rw [plaquette_eq_bonds dy dz g hyz]
  exact emb_hexWord dy dz g

theorem emb_flux (dy dz g : G) (hyz : dy + dz ≠ 0) (f : Fock (Site G)) :
    word (link dy dz maj) (hexagon dy dz g) (emb f) = emb (plaquette dy dz g f) :=
  emb_plaquette dy dz g hyz f

/-- The flux of a hexagon read on an embedded state is the plaquette eigenvalue of the spin
state. -/
theorem emb_flux_eig (dy dz g : G) (hyz : dy + dz ≠ 0) (s : ℝ) (f : Fock (Site G)) :
    eig (word (link dy dz maj) (hexagon dy dz g)) s (emb f) ↔ eig (plaquette dy dz g) s f :=
  (emb_plaquette dy dz g hyz).eig_iff emb_injective s f

end MjFlux

/-! ### The exact solution, read on the spin model -/

section MjSpinSolution

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- **The spectrum of Kitaev's spin model.** `E` is an energy of the spin Hamiltonian exactly when
it is a signed sum of the singular values of the hopping matrix of some gauge sector whose
occupation pattern has the allowed parity. -/
theorem spinSpectrum (dy dz : G) (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤)
    (x y z E : ℝ) :
    (∃ f : Fock (Site G), f ≠ 0 ∧ eig (spinH dy dz x y z) E f) ↔
      ∃ U : Gauge G, ∃ (L R : Sq G) (s : G → ℝ) (p : ℝ),
        orth L ∧ orth R ∧ (∀ i, 0 ≤ s i) ∧ L * diagonal s * Rᵀ = hopping dy dz x y z U ∧
        (∃ v, v ≠ 0 ∧ joint (pairs (modes dy dz maj L R)) (fun _ => 1) v ∧
          eig (total maj) p v) ∧
        ∃ r : G → Bool, level s (phase ∘ r) = E ∧ p * parity (occupation U r) = 1 :=
  (maj_levels dy dz x y z E).symm.trans (fullSpectrum dy dz hgen majCAR majDim x y z E)

/-- Every energy of the spin model is at least the vacuum energy of some gauge sector. -/
theorem spinLowerBound (dy dz : G) {x y z E : ℝ}
    (h : ∃ f : Fock (Site G), f ≠ 0 ∧ eig (spinH dy dz x y z) E f) :
    ∃ U : Gauge G, energy dy dz x y z U ≤ E := by
  obtain ⟨U, hU⟩ := sectorFromPhysical dy dz majCAR ((maj_levels dy dz x y z E).2 h)
  exact ⟨U, lowerSector dy dz majCAR hU⟩

/-- Every level of a gauge sector is an energy of the spin model, carried by a spin state whose
plaquettes read the fluxes of the sector. -/
theorem spinSector (dy dz : G) (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤)
    (hyz : dy + dz ≠ 0) {x y z E : ℝ} {U : Gauge G} (h : resolved dy dz maj x y z U E) :
    ∃ f : Fock (Site G), f ≠ 0 ∧ eig (spinH dy dz x y z) E f ∧
      ∀ g, eig (plaquette dy dz g) (flux U (hexagon dy dz g)) f := by
  obtain ⟨v, hv, hp, hen, hf⟩ := physicalFromSector dy dz hgen majCAR h
  obtain ⟨f, rfl⟩ := (maj_physical v).1 hp
  exact ⟨f, fun e => hv (by rw [e, map_zero]),
    ((emb_hamiltonian dy dz x y z).eig_iff emb_injective E f).1 hen,
    fun g => (emb_flux_eig dy dz g hyz _ f).1 (hf _ (hexClosed dy dz g))⟩

/-- **The lowest level of every gauge sector is an energy of the spin model**: it is the vacuum
energy of the sector or that energy plus twice the smallest singular value, and a spin state of
that energy reads the fluxes of the sector on every plaquette. -/
theorem spinSectorFloor (dy dz : G) (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤)
    (hyz : dy + dz ≠ 0) (x y z : ℝ) (U : Gauge G) :
    ∃ (s : G → ℝ) (i : G) (e : ℝ), (∀ j, 0 ≤ s j) ∧ (∀ j, s i ≤ s j) ∧
      nuclear (hopping dy dz x y z U) = ∑ j, s j ∧
      (e = energy dy dz x y z U ∨ e = energy dy dz x y z U + 2 * s i) ∧
      ∃ f : Fock (Site G), f ≠ 0 ∧ eig (spinH dy dz x y z) e f ∧
        ∀ g, eig (plaquette dy dz g) (flux U (hexagon dy dz g)) f := by
  obtain ⟨s, i, e, hs, hi, hn, he, hr, -⟩ := sectorFloor dy dz majCAR majDim x y z U
  exact ⟨s, i, e, hs, hi, hn, he, spinSector dy dz hgen hyz hr⟩

/-- **A pair of flux excitations of the spin model.** For all couplings there is an energy
eigenstate of the spin Hamiltonian whose plaquette operator reads `-1` on exactly the two hexagons
that share the z-bond `(g, 2)` and `+1` on every other hexagon. -/
theorem spinTwoFlux (dy dz : G) (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤)
    (hdy : dy ≠ 0) (hyz : dy + dz ≠ 0) (x y z : ℝ) (g : G) :
    ∃ (E : ℝ) (f : Fock (Site G)), f ≠ 0 ∧ eig (spinH dy dz x y z) E f ∧
      ∀ h, eig (plaquette dy dz h) (if h = g ∨ h + dy = g then -1 else 1) f := by
  obtain ⟨E, v, hv, hp, hen, hf⟩ := createTwoFlux dy dz hgen majCAR majDim hdy x y z g
  obtain ⟨f, rfl⟩ := (maj_physical v).1 hp
  exact ⟨E, f, fun e => hv (by rw [e, map_zero]),
    ((emb_hamiltonian dy dz x y z).eig_iff emb_injective E f).1 hen,
    fun h => (emb_flux_eig dy dz h hyz _ f).1 (hf h)⟩

end MjSpinSolution

end PartB3

section PartH1

open Matrix

/-! ## 10. From the fluxes of a state to its gauge sector

A constrained energy eigenstate that is an eigenvector of the hexagon flux operators lies over a
gauge sector whose hexagon fluxes are the eigenvalues of the state. So a statement about the six-spin
plaquette eigenvalues of a spin state is a statement about the hexagon fluxes of the gauge sector
that carries it. -/

section FluxSector

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)
    {V : Type} [AddCommGroup V] [Module ℂ V] {a : System G V} {x y z E : ℝ}

/-- **The gauge sector of a state with given hexagon fluxes.** If a nonzero state with every
constraint `D = 1` is an energy eigenstate and an eigenvector of the flux operator of every hexagon,
with eigenvalues `w`, then the energy is a level of a gauge sector whose flux through every hexagon
is `w`. -/
theorem sectorFromFlux (ha : CAR a) {w : G → ℝ} {v : V} (hv : v ≠ 0) (hp : physical a v)
    (hH : eig (hamiltonian dy dz a x y z) E v)
    (hw : ∀ h, eig (word (link dy dz a) (hexagon dy dz h)) (w h) v) :
    ∃ U : Gauge G, resolved dy dz a x y z U E ∧ ∀ h, flux U (hexagon dy dz h) = w h := by
  let P := fun u => eig (total a) 1 u ∧ eig (hamiltonian dy dz a x y z) E u ∧
    ∀ h, eig (word (link dy dz a) (hexagon dy dz h)) (w h) u
  have stable (e b u) (h : P u) : P (u + phase b • link dy dz a e u) := by
    have ht : Commute (total a) (link dy dz a e) :=
      ((totalAnti ha _).two (totalAnti ha _)).smul_right _
    exact ⟨h.1.add ((h.1.move ht).scale _),
      h.2.1.add ((h.2.1.move (linkIntegral dy dz ha x y z e)).scale _),
      fun k => (h.2.2 k).add (((h.2.2 k).move
        (wordComm (fun f => linkComm dy dz ha e f) (hexagon dy dz k)).symm).scale _)⟩
  obtain ⟨g, u, hu, hP, he⟩ := jointSelect _ (linkSq dy dz ha) (linkComm dy dz ha) P stable hv
    ⟨totalPhysical hp, hH, hw⟩
  have hj : joint (link dy dz a) (value (field g)) u := by
    rw [fieldValue]
    exact he
  refine ⟨field g, ⟨u, hu, hj, hP.1, hP.2.1⟩, fun h => ?_⟩
  have h1 : eig (word (link dy dz a) (hexagon dy dz h)) (flux (field g) (hexagon dy dz h)) u :=
    wordEig hj _
  exact h1.unique (hP.2.2 h) hu

end FluxSector

end PartH1

section PartH2

open Matrix

/-! ## 11. From the plaquettes of a spin state to its gauge sector -/

section SpinHead

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (dy dz : G)

/-- **The gauge sector of a spin eigenstate.** If a nonzero spin state is an energy eigenstate of
Kitaev's Hamiltonian and an eigenvector of every plaquette operator, with eigenvalues `w`, then its
energy is a level of a gauge sector whose flux through every hexagon is `w`: a signed sum of the
singular values of the hopping matrix of that sector. -/
theorem spinFluxSector (hyz : dy + dz ≠ 0) {x y z E : ℝ} {w : G → ℝ} {f : Fock (Site G)}
    (hf : f ≠ 0) (hE : eig (spinH dy dz x y z) E f)
    (hw : ∀ g, eig (plaquette dy dz g) (w g) f) :
    ∃ U : Gauge G, resolved dy dz maj x y z U E ∧ ∀ g, flux U (hexagon dy dz g) = w g :=
  sectorFromFlux dy dz majCAR (fun e => hf (emb_injective (by rw [e, map_zero])))
    ((maj_physical (emb f)).2 ⟨f, rfl⟩)
    (((emb_hamiltonian dy dz x y z).eig_iff emb_injective E f).2 hE)
    (fun g => (emb_flux_eig dy dz g hyz (w g) f).2 (hw g))

end SpinHead

end PartH2

section PartC

open Matrix

/-! ## C. The uniform sector in momentum space, the gap bound and the coupling triangle

In the uniform gauge (every bond sign `+1`) the hopping matrix is invariant under the translations of
the torus `G`, so the plane waves (the additive characters of `G`) diagonalise it: `blochEigen`,
`blochEigenT`, `blochGram`. The singular values, which are the Majorana mode energies of the sector,
are exactly `‖blochF ψ‖` over the characters `ψ` (`blochSingular`), and the sum of singular values is
`∑ ψ, ‖blochF ψ‖` (`blochNuclear`). In every gauge sector on every torus all singular values are at
least `|z| - |x| - |y|` (and the two permuted bounds): `gapHoppingZ`, `gapHoppingX`, `gapHoppingY`,
`gapSingular`. On the infinite lattice `x + y e^{i θ2} + z e^{i θ1}` has a zero exactly when the three
couplings obey the triangle inequalities (`triCriterion`), and then the uniform sector of large tori
has levels as small as one likes (`gapless`, `gaplessLevel`). -/

section GapNorm

/-- The Euclidean length of a real vector. -/
def gapNorm {n : Type} [Fintype n] (v : n → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

theorem gapNorm_add_le {n : Type} [Fintype n] (u w : n → ℝ) :
    gapNorm (u + w) ≤ gapNorm u + gapNorm w := by
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have cs : u ⬝ᵥ w ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (w ⬝ᵥ w) := by
    have h : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
      have h0 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
      simpa [dotProduct, sq] using h0
    calc u ⬝ᵥ w ≤ |u ⬝ᵥ w| := le_abs_self _
      _ ≤ Real.sqrt ((u ⬝ᵥ u) * (w ⬝ᵥ w)) := Real.abs_le_sqrt h
      _ = Real.sqrt (u ⬝ᵥ u) * Real.sqrt (w ⬝ᵥ w) := Real.sqrt_mul hu _
  unfold gapNorm
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_dotProduct,
    dotProduct_add, dotProduct_add, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hw, dotProduct_comm w u]
  linarith

theorem gapNorm_smul {n : Type} [Fintype n] (c : ℝ) (u : n → ℝ) :
    gapNorm (c • u) = |c| * gapNorm u := by
  unfold gapNorm
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

theorem gapNorm_orth {n : Type} [Fintype n] [DecidableEq n] {P : Sq n} (hP : orth P)
    (u : n → ℝ) : gapNorm (P *ᵥ u) = gapNorm u := by
  unfold gapNorm
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_eq_one_comm.mp hP, Matrix.one_mulVec]

theorem gapNorm_single {n : Type} [Fintype n] [DecidableEq n] (k : n) (c : ℝ) :
    gapNorm (Pi.single k c) = |c| := by
  unfold gapNorm
  rw [single_dotProduct, Pi.single_eq_same, Real.sqrt_mul_self_eq_abs]

/-- Three orthogonal matrices with weights `a, b, c`: the combination shortens no vector by more
than the factor `|c| - |a| - |b|`. -/
theorem gapThree {n : Type} [Fintype n] [DecidableEq n] {P Q R : Sq n} (hP : orth P)
    (hQ : orth Q) (hR : orth R) (a b c : ℝ) (v : n → ℝ) :
    (|c| - |a| - |b|) * gapNorm v ≤
      gapNorm (a • (P *ᵥ v) + b • (Q *ᵥ v) + c • (R *ᵥ v)) := by
  have e : c • (R *ᵥ v) = (a • (P *ᵥ v) + b • (Q *ᵥ v) + c • (R *ᵥ v)) +
      ((-a) • (P *ᵥ v) + (-b) • (Q *ᵥ v)) := by
    simp only [neg_smul]
    abel
  have h1 := gapNorm_add_le (a • (P *ᵥ v) + b • (Q *ᵥ v) + c • (R *ᵥ v))
    ((-a) • (P *ᵥ v) + (-b) • (Q *ᵥ v))
  have h2 := gapNorm_add_le ((-a) • (P *ᵥ v)) ((-b) • (Q *ᵥ v))
  rw [← e, gapNorm_smul, gapNorm_orth hR] at h1
  rw [gapNorm_smul, gapNorm_smul, gapNorm_orth hP, gapNorm_orth hQ, abs_neg, abs_neg] at h2
  linarith

end GapNorm

section Bloch

variable {G : Type} [AddCommGroup G]

/-- Kitaev's `f` at the lattice momentum of the plane wave `ψ`: `x + y ψ(-dy) + z ψ(dz)`, that is
`Jx + Jy e^{i θ2} + Jz e^{i θ1}` with `e^{i θ1} = ψ dz` and `e^{i θ2} = ψ (-dy)`. -/
def blochF (dy dz : G) (x y z : ℝ) (ψ : AddChar G ℂ) : ℂ :=
  (x : ℂ) + (y : ℂ) * ψ (-dy) + (z : ℂ) * ψ dz

variable [Fintype G] [DecidableEq G]

/-- The uniform-gauge hopping matrix acting on a complex amplitude on the cells. -/
theorem blochAct (dy dz : G) (x y z : ℝ) (φ : G → ℂ) (i : G) :
    ((hopping dy dz x y z (flat G)).map Complex.ofRealHom *ᵥ φ) i =
      (x : ℂ) * φ i + (y : ℂ) * φ (i - dy) + (z : ℂ) * φ (i + dz) := by
  have e (j : G) : hopping dy dz x y z (flat G) i j =
      (if j = i then x else 0) + (if j + dy = i then y else 0) + (if i + dz = j then z else 0) := by
    simp [hopping, weighted, value, flat]
  have s1 : ∑ j, ((if j = i then x else 0 : ℝ) : ℂ) * φ j = (x : ℂ) * φ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    · simp
  have s2 : ∑ j, ((if j + dy = i then y else 0 : ℝ) : ℂ) * φ j = (y : ℂ) * φ (i - dy) := by
    rw [Finset.sum_eq_single (i - dy)]
    · simp
    · intro j _ h
      have hne : j + dy ≠ i := fun e' => h (eq_sub_of_add_eq e')
      simp [hne]
    · simp
  have s3 : ∑ j, ((if i + dz = j then z else 0 : ℝ) : ℂ) * φ j = (z : ℂ) * φ (i + dz) := by
    rw [Finset.sum_eq_single (i + dz)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, e]
  rw [← s1, ← s2, ← s3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_add]
  ring

/-- The transposed uniform-gauge hopping matrix acting on a complex amplitude. -/
theorem blochActT (dy dz : G) (x y z : ℝ) (φ : G → ℂ) (i : G) :
    ((hopping dy dz x y z (flat G))ᵀ.map Complex.ofRealHom *ᵥ φ) i =
      (x : ℂ) * φ i + (y : ℂ) * φ (i + dy) + (z : ℂ) * φ (i - dz) := by
  have e (j : G) : hopping dy dz x y z (flat G) j i =
      (if i = j then x else 0) + (if i + dy = j then y else 0) + (if j + dz = i then z else 0) := by
    simp [hopping, weighted, value, flat]
  have s1 : ∑ j, ((if i = j then x else 0 : ℝ) : ℂ) * φ j = (x : ℂ) * φ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  have s2 : ∑ j, ((if i + dy = j then y else 0 : ℝ) : ℂ) * φ j = (y : ℂ) * φ (i + dy) := by
    rw [Finset.sum_eq_single (i + dy)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  have s3 : ∑ j, ((if j + dz = i then z else 0 : ℝ) : ℂ) * φ j = (z : ℂ) * φ (i - dz) := by
    rw [Finset.sum_eq_single (i - dz)]
    · simp
    · intro j _ h
      have hne : j + dz ≠ i := fun e' => h (eq_sub_of_add_eq e')
      simp [hne]
    · simp
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, e]
  rw [← s1, ← s2, ← s3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_add]
  ring

/-- **Bloch.** Every plane wave of the torus is an eigenvector of the uniform-gauge hopping matrix,
with eigenvalue Kitaev's `f` at its momentum. -/
theorem blochEigen (dy dz : G) (x y z : ℝ) (ψ : AddChar G ℂ) :
    (hopping dy dz x y z (flat G)).map Complex.ofRealHom *ᵥ (⇑ψ) =
      blochF dy dz x y z ψ • (⇑ψ) := by
  funext i
  rw [blochAct, Pi.smul_apply, smul_eq_mul, blochF, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  ring

/-- The transposed matrix has the conjugate eigenvalue on the same plane wave. -/
theorem blochEigenT (dy dz : G) (x y z : ℝ) (ψ : AddChar G ℂ) :
    (hopping dy dz x y z (flat G))ᵀ.map Complex.ofRealHom *ᵥ (⇑ψ) =
      (starRingEnd ℂ) (blochF dy dz x y z ψ) • (⇑ψ) := by
  funext i
  rw [blochActT, Pi.smul_apply, smul_eq_mul, blochF, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  simp only [map_add, map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_conj, Complex.conj_conj]
  ring

/-- `M Mᵀ` multiplies each plane wave by `‖f‖²`: the squared Majorana level at that momentum. -/
theorem blochGram (dy dz : G) (x y z : ℝ) (ψ : AddChar G ℂ) :
    (hopping dy dz x y z (flat G) * (hopping dy dz x y z (flat G))ᵀ).map Complex.ofRealHom *ᵥ
      (⇑ψ) = ((‖blochF dy dz x y z ψ‖ ^ 2 : ℝ) : ℂ) • (⇑ψ) := by
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, blochEigenT, Matrix.mulVec_smul, blochEigen,
    smul_smul, mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### The gap bound in every gauge sector -/

theorem gapWeightedOrth (d : G) {a : G → ℝ} (ha : signVec a) :
    orth (weighted (fun g => g + d) a) := by
  unfold orth
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single (i - d)]
    · simp [weighted, ha (i - d)]
    · intro j _ hj
      have hne : j + d ≠ i := fun e => hj (eq_sub_of_add_eq e)
      simp [weighted, hne]
    · intro hni
      exact absurd (Finset.mem_univ _) hni
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases e : j + d = i
    · have hk : j + d ≠ k := fun e' => h (e.symm.trans e')
      simp [weighted, hk]
    · simp [weighted, e]

theorem gapWeightedOrthId {a : G → ℝ} (ha : signVec a) : orth (weighted id a) := by
  have h := gapWeightedOrth (0 : G) ha
  rwa [show (fun g : G => g + 0) = id from funext add_zero] at h

theorem gapHoppingSplit (dy dz : G) (x y z : ℝ) (U : Gauge G) (v : G → ℝ) :
    hopping dy dz x y z U *ᵥ v =
      x • (weighted id (fun g => value U (g, 0)) *ᵥ v) +
      y • (weighted (fun g => g + dy) (fun g => value U (g, 1)) *ᵥ v) +
      z • ((weighted (fun g => g + dz) (fun g => value U (g, 2)))ᵀ *ᵥ v) := by
  simp only [hopping, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- In every gauge sector the hopping matrix shortens no vector by more than `|z| - |x| - |y|`. -/
theorem gapHoppingZ (dy dz : G) (x y z : ℝ) (U : Gauge G) (v : G → ℝ) :
    (|z| - |x| - |y|) * gapNorm v ≤ gapNorm (hopping dy dz x y z U *ᵥ v) := by
  rw [gapHoppingSplit]
  exact gapThree (gapWeightedOrthId fun g => valueSign U (g, 0))
    (gapWeightedOrth dy fun g => valueSign U (g, 1))
    (orthT (gapWeightedOrth dz fun g => valueSign U (g, 2))) x y z v

theorem gapHoppingX (dy dz : G) (x y z : ℝ) (U : Gauge G) (v : G → ℝ) :
    (|x| - |y| - |z|) * gapNorm v ≤ gapNorm (hopping dy dz x y z U *ᵥ v) := by
  rw [gapHoppingSplit, add_rotate]
  exact gapThree (gapWeightedOrth dy fun g => valueSign U (g, 1))
    (orthT (gapWeightedOrth dz fun g => valueSign U (g, 2)))
    (gapWeightedOrthId fun g => valueSign U (g, 0)) y z x v

theorem gapHoppingY (dy dz : G) (x y z : ℝ) (U : Gauge G) (v : G → ℝ) :
    (|y| - |x| - |z|) * gapNorm v ≤ gapNorm (hopping dy dz x y z U *ᵥ v) := by
  rw [gapHoppingSplit, add_right_comm]
  exact gapThree (gapWeightedOrthId fun g => valueSign U (g, 0))
    (orthT (gapWeightedOrth dz fun g => valueSign U (g, 2)))
    (gapWeightedOrth dy fun g => valueSign U (g, 1)) x z y v

/-- **Gap outside the coupling triangle.** In every gauge sector on every torus, every singular
value of the hopping matrix (every Majorana mode energy) is at least each of the three numbers
`|z| - |x| - |y|`, `|x| - |y| - |z|`, `|y| - |x| - |z|`. -/
theorem gapSingular (dy dz : G) (x y z : ℝ) (U : Gauge G) {L R : Sq G} {s : G → ℝ}
    (hl : orth L) (hr : orth R) (hs : ∀ i, 0 ≤ s i)
    (h : L * diagonal s * Rᵀ = hopping dy dz x y z U) (k : G) :
    max (|z| - |x| - |y|) (max (|x| - |y| - |z|) (|y| - |x| - |z|)) ≤ s k := by
  have hv : gapNorm (R *ᵥ Pi.single k (1 : ℝ)) = 1 := by
    rw [gapNorm_orth hr, gapNorm_single, abs_one]
  have hw : gapNorm (hopping dy dz x y z U *ᵥ (R *ᵥ Pi.single k (1 : ℝ))) = s k := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hr, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, gapNorm_orth hl, gapNorm_single,
      mul_one, abs_of_nonneg (hs k)]
  have hz := gapHoppingZ dy dz x y z U (R *ᵥ Pi.single k (1 : ℝ))
  have hx := gapHoppingX dy dz x y z U (R *ᵥ Pi.single k (1 : ℝ))
  have hy := gapHoppingY dy dz x y z U (R *ᵥ Pi.single k (1 : ℝ))
  rw [hv, hw, mul_one] at hz hx hy
  exact max_le hz (max_le hx hy)

end Bloch

section Triangle

theorem triSum {u v w : ℂ} (h : u + v + w = 0) : ‖u‖ ≤ ‖v‖ + ‖w‖ := by
  have e : u = -(v + w) := by linear_combination h
  rw [e, norm_neg]
  exact norm_add_le v w

theorem triPhase (r : ℝ) : ∃ φ : ℝ, (r : ℂ) = ((|r| : ℝ) : ℂ) * Complex.exp (φ * Complex.I) := by
  rcases le_total 0 r with h | h
  · exact ⟨0, by simp [abs_of_nonneg h]⟩
  · exact ⟨Real.pi, by simp [abs_of_nonpos h, Complex.exp_pi_mul_I]⟩

theorem triPhaseInv (r : ℝ) :
    ∃ φ : ℝ, ((|r| : ℝ) : ℂ) = (r : ℂ) * Complex.exp (φ * Complex.I) := by
  rcases le_total 0 r with h | h
  · exact ⟨0, by simp [abs_of_nonneg h]⟩
  · exact ⟨Real.pi, by simp [abs_of_nonpos h, Complex.exp_pi_mul_I]⟩

/-- Three nonnegative lengths obeying the triangle inequalities close up into a triangle. -/
theorem triNonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    ∃ β γ : ℝ, (a : ℂ) + (b : ℂ) * Complex.exp (β * Complex.I) +
      (c : ℂ) * Complex.exp (γ * Complex.I) = 0 := by
  obtain ⟨t, ht1, ht2, ht⟩ :
      ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ 2 * a * b * t = c ^ 2 - a ^ 2 - b ^ 2 := by
    by_cases hab : a * b = 0
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      rcases mul_eq_zero.mp hab with h | h
      · have e : c = b := le_antisymm (by linarith) (by linarith)
        rw [h, e]
        ring
      · have e : c = a := le_antisymm (by linarith) (by linarith)
        rw [h, e]
        ring
    · have hp : 0 < a * b := lt_of_le_of_ne (mul_nonneg ha hb) (Ne.symm hab)
      have h2ab : (0 : ℝ) < 2 * (a * b) := by linarith
      refine ⟨(c ^ 2 - a ^ 2 - b ^ 2) / (2 * (a * b)), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ h2ab]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
      · rw [div_le_iff₀ h2ab]
        nlinarith [mul_nonneg (sub_nonneg.mpr h3) (add_nonneg (add_nonneg ha hb) hc)]
      · have hane : a ≠ 0 := left_ne_zero_of_mul hab
        have hbne : b ≠ 0 := right_ne_zero_of_mul hab
        field_simp
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht1 ht2
  have hns : Complex.normSq ((a : ℂ) + (b : ℂ) *
      Complex.exp ((Real.arccos t : ℝ) * Complex.I)) = c * c := by
    have hs := Real.sin_sq_add_cos_sq (Real.arccos t)
    rw [hcos] at hs
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, zero_mul,
      sub_zero, add_zero, zero_add]
    linear_combination ht + b ^ 2 * hs
  have hn : ‖(a : ℂ) + (b : ℂ) * Complex.exp ((Real.arccos t : ℝ) * Complex.I)‖ = c := by
    rw [Complex.norm_def, hns, Real.sqrt_mul_self hc]
  refine ⟨Real.arccos t, Complex.arg (-((a : ℂ) + (b : ℂ) *
    Complex.exp ((Real.arccos t : ℝ) * Complex.I))), ?_⟩
  have hw := Complex.norm_mul_exp_arg_mul_I (-((a : ℂ) + (b : ℂ) *
    Complex.exp ((Real.arccos t : ℝ) * Complex.I)))
  rw [norm_neg, hn] at hw
  rw [hw]
  ring

/-- **The coupling triangle.** On the infinite lattice the Majorana spectrum `|x + y e^{i θ2} +
z e^{i θ1}|` of the uniform sector reaches zero at some momentum exactly when the three couplings
obey the triangle inequalities. -/
theorem triCriterion (x y z : ℝ) :
    (∃ θ1 θ2 : ℝ, (x : ℂ) + (y : ℂ) * Complex.exp (θ2 * Complex.I) +
      (z : ℂ) * Complex.exp (θ1 * Complex.I) = 0) ↔
      |x| ≤ |y| + |z| ∧ |y| ≤ |x| + |z| ∧ |z| ≤ |x| + |y| := by
  constructor
  · rintro ⟨θ1, θ2, h⟩
    have nx : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have ny : ‖(y : ℂ) * Complex.exp (θ2 * Complex.I)‖ = |y| := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have nz : ‖(z : ℂ) * Complex.exp (θ1 * Complex.I)‖ = |z| := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨?_, ?_, ?_⟩
    · have h' := triSum h
      rwa [nx, ny, nz] at h'
    · have h' := triSum (show (y : ℂ) * Complex.exp (θ2 * Complex.I) + (x : ℂ) +
        (z : ℂ) * Complex.exp (θ1 * Complex.I) = 0 by linear_combination h)
      rwa [nx, ny, nz] at h'
    · have h' := triSum (show (z : ℂ) * Complex.exp (θ1 * Complex.I) + (x : ℂ) +
        (y : ℂ) * Complex.exp (θ2 * Complex.I) = 0 by linear_combination h)
      rwa [nx, ny, nz] at h'
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨β, γ, hβγ⟩ := triNonneg (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) h1 h2 h3
    obtain ⟨φx, hx⟩ := triPhase x
    obtain ⟨φy, hy⟩ := triPhaseInv y
    obtain ⟨φz, hz⟩ := triPhaseInv z
    refine ⟨φz + γ + φx, φy + β + φx, ?_⟩
    have e : (x : ℂ) + (y : ℂ) * Complex.exp (((φy + β + φx : ℝ) : ℂ) * Complex.I) +
        (z : ℂ) * Complex.exp (((φz + γ + φx : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((φx : ℂ) * Complex.I) * (((|x| : ℝ) : ℂ) +
          ((|y| : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I) +
          ((|z| : ℝ) : ℂ) * Complex.exp ((γ : ℂ) * Complex.I)) := by
      rw [hy, hz]
      conv_lhs => rw [hx]
      simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [e, hβγ, mul_zero]

end Triangle

section BlochSpectrum

theorem blochRoots {n : Type} [Fintype n] (a : n → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).roots = Finset.univ.val.map a := by
  have h := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map a)
  rw [Multiset.map_map] at h
  exact h

/-- Linear algebra behind the spectrum. If `M = L diag(s) Rᵀ` is a real singular value
decomposition and the complexified `M Mᵀ` is diagonalised by an invertible `P` with eigenvalues
`t j ^ 2`, then the singular values `s` are the numbers `t`, with multiplicity. -/
theorem blochMultiset {n : Type} [Fintype n] [DecidableEq n] {M L R : Sq n} {s : n → ℝ}
    (hl : orth L) (hr : orth R) (hs : ∀ i, 0 ≤ s i) (h : L * diagonal s * Rᵀ = M)
    {P Q : Matrix n n ℂ} (hPQ : P * Q = 1) {t : n → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hE : (M * Mᵀ).map Complex.ofRealHom * P =
      P * diagonal (fun j => ((t j ^ 2 : ℝ) : ℂ))) :
    Finset.univ.val.map s = Finset.univ.val.map t := by
  have gram : M * Mᵀ = L * (diagonal (fun i => s i * s i) * Lᵀ) := by
    rw [← h, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc (L * diagonal s), ← Matrix.mul_assoc Rᵀ,
      Matrix.mul_eq_one_comm.mp hr, Matrix.one_mul, Matrix.mul_assoc L,
      ← Matrix.mul_assoc (diagonal s), Matrix.diagonal_mul_diagonal]
  have c1 : (M * Mᵀ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (s i * s i)) := by
    rw [gram, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hl,
      Matrix.mul_one, Matrix.charpoly_diagonal]
  have hN : (M * Mᵀ).map Complex.ofRealHom =
      P * (diagonal (fun j => ((t j ^ 2 : ℝ) : ℂ)) * Q) := by
    rw [← Matrix.mul_assoc, ← hE, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have c2 : ((M * Mᵀ).map Complex.ofRealHom).charpoly =
      ∏ j, (Polynomial.X - Polynomial.C ((t j ^ 2 : ℝ) : ℂ)) := by
    rw [hN, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hPQ,
      Matrix.mul_one, Matrix.charpoly_diagonal]
  have c3 : ((M * Mᵀ).map Complex.ofRealHom).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((s i * s i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, c1, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  have hm : Finset.univ.val.map (fun i => ((s i * s i : ℝ) : ℂ)) =
      Finset.univ.val.map (fun j => ((t j ^ 2 : ℝ) : ℂ)) := by
    rw [← blochRoots, ← blochRoots, ← c2, ← c3]
  have hre := congrArg (Multiset.map Complex.re) hm
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  have hsq := congrArg (Multiset.map Real.sqrt) hre
  simp only [Multiset.map_map, Function.comp_def] at hsq
  rw [show (fun i => Real.sqrt (s i * s i)) = s from funext fun i => Real.sqrt_mul_self (hs i),
    show (fun j => Real.sqrt (t j ^ 2)) = t from funext fun j => Real.sqrt_sq (ht j)] at hsq
  exact hsq

end BlochSpectrum

section BlochTable

variable {G : Type} [AddCommGroup G]

/-- The character table of the torus: column `j` is the plane wave `e j`. -/
def blochTable (e : G ≃ AddChar G ℂ) : Matrix G G ℂ := Matrix.of fun i j => e j i

variable [Fintype G] [DecidableEq G]

theorem blochTableInv (e : G ≃ AddChar G ℂ) :
    blochTable e * ((Fintype.card G : ℂ)⁻¹ • (blochTable e)ᴴ) = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ j, (e j) i * (starRingEnd ℂ) ((e j) k) =
      if i = k then (Fintype.card G : ℂ) else 0 := by
    rw [Equiv.sum_comp e (fun ψ : AddChar G ℂ => ψ i * (starRingEnd ℂ) (ψ k))]
    have h := AddChar.sum_apply_eq_ite (i - k)
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj] at h
    rw [h]
    simp only [add_neg_eq_zero]
  calc ∑ j, blochTable e i j * ((Fintype.card G : ℂ)⁻¹ • (blochTable e)ᴴ) j k
      = (Fintype.card G : ℂ)⁻¹ * ∑ j, (e j) i * (starRingEnd ℂ) ((e j) k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [blochTable, Matrix.of_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
          smul_eq_mul, ← starRingEnd_apply]
        ring
    _ = if i = k then 1 else 0 := by
        rw [hsum]
        split_ifs
        · exact inv_mul_cancel₀ hc
        · exact mul_zero _

theorem blochTableEigen (dy dz : G) (x y z : ℝ) (e : G ≃ AddChar G ℂ) :
    (hopping dy dz x y z (flat G) * (hopping dy dz x y z (flat G))ᵀ).map Complex.ofRealHom *
      blochTable e =
      blochTable e * diagonal (fun j => ((‖blochF dy dz x y z (e j)‖ ^ 2 : ℝ) : ℂ)) := by
  ext i j
  have hcol := congrFun (blochGram dy dz x y z (e j)) i
  rw [Pi.smul_apply, smul_eq_mul] at hcol
  rw [Matrix.mul_diagonal, mul_comm]
  exact hcol

/-- **The Majorana levels of the uniform sector.** In every real singular value decomposition of
the uniform-gauge hopping matrix the singular values are exactly the numbers `‖f‖` at the lattice
momenta of the torus, with multiplicity. -/
theorem blochSingular (dy dz : G) (x y z : ℝ) {L R : Sq G} {s : G → ℝ}
    (hl : orth L) (hr : orth R) (hs : ∀ i, 0 ≤ s i)
    (h : L * diagonal s * Rᵀ = hopping dy dz x y z (flat G)) :
    Finset.univ.val.map s =
      Finset.univ.val.map (fun ψ : AddChar G ℂ => ‖blochF dy dz x y z ψ‖) := by
  obtain ⟨e⟩ : Nonempty (G ≃ AddChar G ℂ) := ⟨Fintype.equivOfCardEq AddChar.card_eq.symm⟩
  calc Finset.univ.val.map s
      = Finset.univ.val.map (fun j => ‖blochF dy dz x y z (e j)‖) :=
        blochMultiset hl hr hs h (blochTableInv e) (t := fun j => ‖blochF dy dz x y z (e j)‖)
          (fun j => norm_nonneg _) (blochTableEigen dy dz x y z e)
    _ = (Finset.univ.val.map e).map (fun ψ : AddChar G ℂ => ‖blochF dy dz x y z ψ‖) :=
        (Multiset.map_map (fun ψ : AddChar G ℂ => ‖blochF dy dz x y z ψ‖) (⇑e)
          Finset.univ.val).symm
    _ = Finset.univ.val.map (fun ψ : AddChar G ℂ => ‖blochF dy dz x y z ψ‖) := by
        rw [Multiset.map_univ_val_equiv]

/-- The sum of the singular values of the uniform-gauge hopping matrix (minus the vacuum energy of
the uniform sector) is the sum of `‖f‖` over the lattice momenta. -/
theorem blochNuclear (dy dz : G) (x y z : ℝ) :
    nuclear (hopping dy dz x y z (flat G)) = ∑ ψ : AddChar G ℂ, ‖blochF dy dz x y z ψ‖ := by
  obtain ⟨L, R, s, hl, hr, hs, hd, hn⟩ := singularFactor (hopping dy dz x y z (flat G))
  rw [hn]
  exact congrArg Multiset.sum (blochSingular dy dz x y z hl hr hs hd)

end BlochTable

section Torus

theorem gapExpLip (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have e : (a : ℂ) * Complex.I = (b : ℂ) * Complex.I + Complex.I * ((a - b : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

theorem gapConjExp (r : ℝ) :
    (starRingEnd ℂ) (Complex.exp (((-r : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((r : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    neg_mul_neg]

theorem gapFloor {t : ℝ} (ht : 0 < t) (θ : ℝ) : ∃ p : ℤ, |t * (p : ℝ) - θ| ≤ t := by
  refine ⟨⌊θ / t⌋, ?_⟩
  have l1 := Int.floor_le (θ / t)
  have l2 := Int.lt_floor_add_one (θ / t)
  rw [le_div_iff₀ ht] at l1
  rw [div_lt_iff₀ ht] at l2
  rw [abs_le]
  constructor <;> linarith

theorem gapRoot (n : ℕ) {r : ℝ} {p : ℤ} (h : r * ((n : ℝ) + 1) = 2 * Real.pi * (p : ℝ)) :
    Complex.exp ((r : ℂ) * Complex.I) ^ (n + 1) = 1 := by
  have h' : ((r * ((n : ℝ) + 1) : ℝ) : ℂ) = ((2 * Real.pi * (p : ℝ) : ℝ) : ℂ) := by rw [h]
  have e : ((n + 1 : ℕ) : ℂ) * ((r : ℂ) * Complex.I) =
      (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast at h' ⊢
    linear_combination Complex.I * h'
  rw [← Complex.exp_nat_mul, e, Complex.exp_int_mul_two_pi_mul_I]

/-- Every angle is within `2π/(n+1)` of an angle whose phase is an `(n+1)`-th root of one. -/
theorem gapApprox (n : ℕ) (θ : ℝ) :
    ∃ r : ℝ, |r - θ| ≤ 2 * Real.pi / ((n : ℝ) + 1) ∧
      Complex.exp ((r : ℂ) * Complex.I) ^ (n + 1) = 1 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hNne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hN
  obtain ⟨p, hp⟩ := gapFloor (div_pos (mul_pos two_pos Real.pi_pos) hN) θ
  exact ⟨2 * Real.pi / ((n : ℝ) + 1) * (p : ℝ), hp, gapRoot n (p := p) (by field_simp)⟩

theorem gapApproxNeg (n : ℕ) (θ : ℝ) :
    ∃ r : ℝ, |r - θ| ≤ 2 * Real.pi / ((n : ℝ) + 1) ∧
      Complex.exp (((-r : ℝ) : ℂ) * Complex.I) ^ (n + 1) = 1 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hNne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hN
  obtain ⟨p, hp⟩ := gapFloor (div_pos (mul_pos two_pos Real.pi_pos) hN) θ
  refine ⟨2 * Real.pi / ((n : ℝ) + 1) * (p : ℝ), hp, gapRoot n (p := -p) ?_⟩
  push_cast
  field_simp

/-- The plane wave `(m1, m2) ↦ z1 ^ m1 * z2 ^ m2` on the `L × L` torus, for `L`-th roots of one. -/
def gapTorusChar (L : ℕ) [NeZero L] (z1 z2 : ℂ) (h1 : z1 ^ L = 1) (h2 : z2 ^ L = 1) :
    AddChar (ZMod L × ZMod L) ℂ where
  toFun r := z1 ^ r.1.val * z2 ^ r.2.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add]
    rw [← pow_eq_pow_mod _ h1, ← pow_eq_pow_mod _ h2, pow_add, pow_add]
    ring

theorem gapTorusChar_dz (L : ℕ) [NeZero L] (z1 z2 : ℂ) (h1 : z1 ^ L = 1) (h2 : z2 ^ L = 1) :
    gapTorusChar L z1 z2 h1 h2 ((1 : ZMod L), (0 : ZMod L)) = z1 := by
  change z1 ^ (1 : ZMod L).val * z2 ^ (0 : ZMod L).val = z1
  rw [ZMod.val_zero, pow_zero, mul_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ h1, pow_one]

theorem gapTorusChar_one (L : ℕ) [NeZero L] (z1 z2 : ℂ) (h1 : z1 ^ L = 1) (h2 : z2 ^ L = 1) :
    gapTorusChar L z1 z2 h1 h2 ((0 : ZMod L), (1 : ZMod L)) = z2 := by
  change z1 ^ (0 : ZMod L).val * z2 ^ (1 : ZMod L).val = z2
  rw [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ h2, pow_one]

theorem gapTorusChar_dy (L : ℕ) [NeZero L] (z1 z2 : ℂ) (h1 : z1 ^ L = 1) (h2 : z2 ^ L = 1) :
    gapTorusChar L z1 z2 h1 h2 (-((0 : ZMod L), (1 : ZMod L))) = (starRingEnd ℂ) z2 := by
  rw [AddChar.map_neg_eq_conj, gapTorusChar_one]

/-- **Gapless inside the coupling triangle.** If the three couplings obey the triangle
inequalities, the uniform sector of the `(n+1) × (n+1)` torus has, for suitable `n`, a lattice
momentum at which `‖f‖` is as small as one likes. -/
theorem gapless {x y z : ℝ} (h1 : |x| ≤ |y| + |z|) (h2 : |y| ≤ |x| + |z|)
    (h3 : |z| ≤ |x| + |y|) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ ψ : AddChar (ZMod (n + 1) × ZMod (n + 1)) ℂ,
      ‖blochF ((0 : ZMod (n + 1)), (1 : ZMod (n + 1)))
        ((1 : ZMod (n + 1)), (0 : ZMod (n + 1))) x y z ψ‖ < ε := by
  obtain ⟨θ1, θ2, h0⟩ := (triCriterion x y z).mpr ⟨h1, h2, h3⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((|y| + |z|) * (2 * Real.pi) / ε)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨r1, hr1, hroot1⟩ := gapApprox n θ1
  obtain ⟨r2, hr2, hroot2⟩ := gapApproxNeg n θ2
  refine ⟨n, gapTorusChar (n + 1) _ _ hroot1 hroot2, ?_⟩
  have e : blochF ((0 : ZMod (n + 1)), (1 : ZMod (n + 1)))
      ((1 : ZMod (n + 1)), (0 : ZMod (n + 1))) x y z
      (gapTorusChar (n + 1) _ _ hroot1 hroot2) =
      (y : ℂ) * (Complex.exp ((r2 : ℂ) * Complex.I) - Complex.exp ((θ2 : ℂ) * Complex.I)) +
      (z : ℂ) * (Complex.exp ((r1 : ℂ) * Complex.I) - Complex.exp ((θ1 : ℂ) * Complex.I)) := by
    rw [blochF, gapTorusChar_dy, gapTorusChar_dz, gapConjExp]
    linear_combination h0
  rw [e]
  calc ‖(y : ℂ) * (Complex.exp ((r2 : ℂ) * Complex.I) - Complex.exp ((θ2 : ℂ) * Complex.I)) +
        (z : ℂ) * (Complex.exp ((r1 : ℂ) * Complex.I) - Complex.exp ((θ1 : ℂ) * Complex.I))‖
      ≤ ‖(y : ℂ) * (Complex.exp ((r2 : ℂ) * Complex.I) - Complex.exp ((θ2 : ℂ) * Complex.I))‖ +
        ‖(z : ℂ) * (Complex.exp ((r1 : ℂ) * Complex.I) - Complex.exp ((θ1 : ℂ) * Complex.I))‖ :=
        norm_add_le _ _
    _ = |y| * ‖Complex.exp ((r2 : ℂ) * Complex.I) - Complex.exp ((θ2 : ℂ) * Complex.I)‖ +
        |z| * ‖Complex.exp ((r1 : ℂ) * Complex.I) - Complex.exp ((θ1 : ℂ) * Complex.I)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ |y| * (2 * Real.pi / ((n : ℝ) + 1)) + |z| * (2 * Real.pi / ((n : ℝ) + 1)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left ((gapExpLip r2 θ2).trans hr2) (abs_nonneg y))
          (mul_le_mul_of_nonneg_left ((gapExpLip r1 θ1).trans hr1) (abs_nonneg z))
    _ < ε := by
        have hn' := (div_lt_iff₀ hε).mp hn
        rw [← add_mul, ← mul_div_assoc, div_lt_iff₀ hN]
        linarith

/-- The same in terms of Majorana levels: inside the coupling triangle the uniform sector of a
suitable torus has a singular value below any given positive number. -/
theorem gaplessLevel {x y z : ℝ} (h1 : |x| ≤ |y| + |z|) (h2 : |y| ≤ |x| + |z|)
    (h3 : |z| ≤ |x| + |y|) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (L R : Sq (ZMod (n + 1) × ZMod (n + 1))) (s : ZMod (n + 1) × ZMod (n + 1) → ℝ),
      orth L → orth R → (∀ i, 0 ≤ s i) →
      L * diagonal s * Rᵀ = hopping ((0 : ZMod (n + 1)), (1 : ZMod (n + 1)))
        ((1 : ZMod (n + 1)), (0 : ZMod (n + 1))) x y z (flat (ZMod (n + 1) × ZMod (n + 1))) →
      ∃ i, s i < ε := by
  obtain ⟨n, ψ, hψ⟩ := gapless h1 h2 h3 hε
  refine ⟨n, fun L R s hl hr hs h => ?_⟩
  have hmem : ‖blochF ((0 : ZMod (n + 1)), (1 : ZMod (n + 1)))
      ((1 : ZMod (n + 1)), (0 : ZMod (n + 1))) x y z ψ‖ ∈ Finset.univ.val.map s := by
    rw [blochSingular _ _ x y z hl hr hs h]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val ψ)
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
  exact ⟨i, lt_of_eq_of_lt hi hψ⟩

end Torus

end PartC

section PartD1

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Reflection positivity for real matrices

A state of a two-sided system is a real matrix `Φ` (rows: configurations of the left half, columns:
configurations of the mirror half). A reflection-symmetric Hamiltonian acts as
`Φ ↦ A Φ + Φ A - Σ c_j C_j Φ C_jᵀ` with `A` symmetric and `c_j ≥ 0`. -/

section RPMatrix

variable {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]

omit [DecidableEq n] in
theorem traceBlocks (A B C D : Sq n) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem rpCross (Φ C : Sq n) :
    2 * (Φᵀ * C * Φ * Cᵀ).trace ≤
      (leftRoot Φ * C * leftRoot Φ * Cᵀ).trace + (leftRoot Φᵀ * C * leftRoot Φᵀ * Cᵀ).trace := by
  have hm := crossPSD Φ
  have hp : (fromBlocks (leftRoot Φ) Φ Φᵀ (leftRoot Φᵀ)).PosSemidef := by
    have h := hm.conjTranspose_mul_mul_same (fromBlocks (1 : Sq n) (0 : Sq n) (0 : Sq n) (-1 : Sq n))
    simpa [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_multiply] using h
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (nonneg_iff_posSemidef.mpr hp)
  rw [starT] at hB
  have h := (hm.conjTranspose_mul_mul_same (fromBlocks Cᵀ 0 0 Cᵀ * Bᵀ)).trace_nonneg
  have e : ((fromBlocks Cᵀ 0 0 Cᵀ * Bᵀ)ᴴ * fromBlocks (leftRoot Φ) (-Φ) (-Φᵀ) (leftRoot Φᵀ) *
      (fromBlocks Cᵀ 0 0 Cᵀ * Bᵀ)).trace =
      (fromBlocks C 0 0 C * fromBlocks (leftRoot Φ) (-Φ) (-Φᵀ) (leftRoot Φᵀ) *
        fromBlocks Cᵀ 0 0 Cᵀ * fromBlocks (leftRoot Φ) Φ Φᵀ (leftRoot Φᵀ)).trace := by
    rw [hB, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, fromBlocks_transpose, transpose_transpose, transpose_zero,
      Matrix.mul_assoc B, Matrix.mul_assoc B, trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  rw [e] at h
  have t1 : (C * leftRoot Φ * Cᵀ * leftRoot Φ).trace = (leftRoot Φ * C * leftRoot Φ * Cᵀ).trace := by
    rw [← trace_transpose (C * leftRoot Φ * Cᵀ * leftRoot Φ)]
    simp only [transpose_mul, transpose_transpose, leftRootSym, Matrix.mul_assoc]
  have t2 : (C * leftRoot Φᵀ * Cᵀ * leftRoot Φᵀ).trace =
      (leftRoot Φᵀ * C * leftRoot Φᵀ * Cᵀ).trace := by
    rw [← trace_transpose (C * leftRoot Φᵀ * Cᵀ * leftRoot Φᵀ)]
    simp only [transpose_mul, transpose_transpose, leftRootSym, Matrix.mul_assoc]
  have t3 : (C * Φ * Cᵀ * Φᵀ).trace = (Φᵀ * C * Φ * Cᵀ).trace := by
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t4 : (C * Φᵀ * Cᵀ * Φ).trace = (Φᵀ * C * Φ * Cᵀ).trace := by
    rw [← trace_transpose (C * Φᵀ * Cᵀ * Φ)]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero,
    Matrix.mul_neg, Matrix.neg_mul, traceBlocks, trace_add, trace_neg, t1, t2, t3, t4] at h
  linarith

/-- The reflection-symmetric Hamiltonian in the matrix picture. -/
def rpH (A : Sq n) (c : κ → ℝ) (C : κ → Sq n) (Φ : Sq n) : Sq n :=
  A * Φ + Φ * A - ∑ j, c j • (C j * Φ * (C j)ᵀ)

/-- The energy form `⟨Φ, H Φ⟩` for the Hilbert-Schmidt inner product. -/
def rpE (A : Sq n) (c : κ → ℝ) (C : κ → Sq n) (Φ : Sq n) : ℝ := (Φᵀ * rpH A c C Φ).trace

omit [DecidableEq n] in
theorem rpE_eq (A : Sq n) (c : κ → ℝ) (C : κ → Sq n) (Φ : Sq n) :
    rpE A c C Φ = (A * (Φ * Φᵀ)).trace + (A * (Φᵀ * Φ)).trace -
      ∑ j, c j * (Φᵀ * C j * Φ * (C j)ᵀ).trace := by
  have h1 : (Φᵀ * (A * Φ)).trace = (A * (Φ * Φᵀ)).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc]
  have h2 : (Φᵀ * (Φ * A)).trace = (A * (Φᵀ * Φ)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
  simp only [rpE, rpH, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, h1, h2,
    Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, Matrix.mul_assoc]

/-- **Reflection positivity.** The two reflected states `√(Φ Φᵀ)` and `√(Φᵀ Φ)` have, on average,
at most the energy of `Φ`. -/
theorem rpEnergy (A : Sq n) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) (C : κ → Sq n) (Φ : Sq n) :
    rpE A c C (leftRoot Φ) + rpE A c C (leftRoot Φᵀ) ≤ 2 * rpE A c C Φ := by
  have hs : ∀ j, c j * (2 * (Φᵀ * C j * Φ * (C j)ᵀ).trace) ≤
      c j * ((leftRoot Φ * C j * leftRoot Φ * (C j)ᵀ).trace +
        (leftRoot Φᵀ * C j * leftRoot Φᵀ * (C j)ᵀ).trace) :=
    fun j => mul_le_mul_of_nonneg_left (rpCross Φ (C j)) (hc j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hs j
  rw [rpE_eq, rpE_eq, rpE_eq]
  simp only [leftRootSym, leftRootSq, transpose_transpose, mul_add, Finset.sum_add_distrib]
    at hsum ⊢
  have e : ∑ j, c j * (2 * (Φᵀ * C j * Φ * (C j)ᵀ).trace) =
      2 * ∑ j, c j * (Φᵀ * C j * Φ * (C j)ᵀ).trace := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e] at hsum
  linarith

end RPMatrix

/-! ## The least eigenvalue of a real symmetric matrix -/

section Spectral

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem symMin [Nonempty κ] {K : Sq κ} (hK : Kᵀ = K) :
    ∃ e : ℝ, (∃ u : κ → ℝ, u ≠ 0 ∧ K *ᵥ u = e • u) ∧ (K - e • (1 : Sq κ)).PosSemidef := by
  have hH : K.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hK]
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min hH.eigenvalues
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hUU : (hH.eigenvectorUnitary : Sq κ) * star (hH.eigenvectorUnitary : Sq κ) = 1 :=
    (hH.eigenvectorUnitary).property.2
  have hUU' : star (hH.eigenvectorUnitary : Sq κ) * (hH.eigenvectorUnitary : Sq κ) = 1 :=
    (hH.eigenvectorUnitary).property.1
  have hKU : K * (hH.eigenvectorUnitary : Sq κ) =
      (hH.eigenvectorUnitary : Sq κ) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have h1 : (hH.eigenvectorUnitary : Sq κ) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        star (hH.eigenvectorUnitary : Sq κ) * (hH.eigenvectorUnitary : Sq κ) =
        (hH.eigenvectorUnitary : Sq κ) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
    rw [← hs] at h1
    exact h1
  refine ⟨hH.eigenvalues i₀, ⟨fun j => (hH.eigenvectorUnitary : Sq κ) j i₀, ?_, ?_⟩, ?_⟩
  · intro h
    have h1 := congrFun (congrFun hUU' i₀) i₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : ∀ j, (hH.eigenvectorUnitary : Sq κ) j i₀ = 0 := fun j => congrFun h j
    simp only [h2, mul_zero, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  · funext j
    have h1 := congrFun (congrFun hKU j) i₀
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h1
    change ∑ k, K j k * (hH.eigenvectorUnitary : Sq κ) k i₀ =
      hH.eigenvalues i₀ * (hH.eigenvectorUnitary : Sq κ) j i₀
    rw [h1, mul_comm]
    rfl
  · have hnn : ∀ i, 0 ≤ hH.eigenvalues i - hH.eigenvalues i₀ := fun i => sub_nonneg.mpr (hi₀ i)
    have hd : diagonal (fun i => hH.eigenvalues i - hH.eigenvalues i₀) =
        diagonal (RCLike.ofReal ∘ hH.eigenvalues) - hH.eigenvalues i₀ • (1 : Sq κ) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    have e : K - hH.eigenvalues i₀ • (1 : Sq κ) =
        (hH.eigenvectorUnitary : Sq κ) *
          diagonal (fun i => hH.eigenvalues i - hH.eigenvalues i₀) *
            (hH.eigenvectorUnitary : Sq κ)ᴴ := by
      rw [hd, ← star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, ← hs, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, hUU]
    rw [e]
    exact (PosSemidef.diagonal hnn).mul_mul_conjTranspose_same _

theorem symMinForm [Nonempty κ] {K : Sq κ} (hK : Kᵀ = K) :
    ∃ e : ℝ, (∃ u : κ → ℝ, u ≠ 0 ∧ K *ᵥ u = e • u) ∧
      (∀ w : κ → ℝ, e * (w ⬝ᵥ w) ≤ w ⬝ᵥ K *ᵥ w) ∧
      ∀ w : κ → ℝ, w ⬝ᵥ K *ᵥ w ≤ e * (w ⬝ᵥ w) → K *ᵥ w = e • w := by
  obtain ⟨e, hu, hM⟩ := symMin hK
  have key : ∀ w : κ → ℝ, star w ⬝ᵥ (K - e • (1 : Sq κ)) *ᵥ w = w ⬝ᵥ K *ᵥ w - e * (w ⬝ᵥ w) := by
    intro w
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  refine ⟨e, hu, fun w => ?_, fun w hw => ?_⟩
  · have h := hM.dotProduct_mulVec_nonneg w
    rw [key] at h
    linarith
  · have h := hM.dotProduct_mulVec_nonneg w
    rw [key] at h
    have hz : star w ⬝ᵥ (K - e • (1 : Sq κ)) *ᵥ w = 0 := by
      rw [key]
      linarith
    have h0 := (hM.dotProduct_mulVec_zero_iff w).mp hz
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0
    exact h0

end Spectral

/-! ## The matrix-picture Hamiltonian as a symmetric matrix on pairs of configurations -/

section Kron

variable {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]

def rpVec (Φ : Sq n) : n × n → ℝ := fun p => Φ p.1 p.2

def kL (A : Sq n) : Sq (n × n) := Matrix.of fun p q => A p.1 q.1 * (if p.2 = q.2 then 1 else 0)

def kR (A : Sq n) : Sq (n × n) := Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * A p.2 q.2

def kC (C : Sq n) : Sq (n × n) := Matrix.of fun p q => C p.1 q.1 * C p.2 q.2

def rpK (A : Sq n) (c : κ → ℝ) (C : κ → Sq n) : Sq (n × n) :=
  kL A + kR A - ∑ j, c j • kC (C j)

theorem kL_mulVec (A Φ : Sq n) : kL A *ᵥ rpVec Φ = rpVec (A * Φ) := by
  funext p
  obtain ⟨a, b⟩ := p
  change ∑ q : n × n, A a q.1 * (if b = q.2 then 1 else 0) * Φ q.1 q.2 = (A * Φ) a b
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem kR_mulVec (A Φ : Sq n) : kR A *ᵥ rpVec Φ = rpVec (Φ * Aᵀ) := by
  funext p
  obtain ⟨a, b⟩ := p
  change ∑ q : n × n, (if a = q.1 then 1 else 0) * A b q.2 * Φ q.1 q.2 = (Φ * Aᵀ) a b
  rw [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro a' _ ha
    simp [Ne.symm ha]
  · intro h
    exact absurd (Finset.mem_univ a) h

omit [DecidableEq n] in
theorem kC_mulVec (C Φ : Sq n) : kC C *ᵥ rpVec Φ = rpVec (C * Φ * Cᵀ) := by
  funext p
  obtain ⟨a, b⟩ := p
  change ∑ q : n × n, C a q.1 * C b q.2 * Φ q.1 q.2 = (C * Φ * Cᵀ) a b
  rw [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a' _ => by rw [transpose_apply]; ring

omit [Fintype n] [DecidableEq n] [Fintype κ] in
theorem sum_mulVec' {m : Type} [Fintype m] (s : Finset κ) (f : κ → Sq m) (v : m → ℝ) :
    (∑ j ∈ s, f j) *ᵥ v = ∑ j ∈ s, f j *ᵥ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_mulVec, ih]

theorem rpK_mulVec {A : Sq n} (hA : Aᵀ = A) (c : κ → ℝ) (C : κ → Sq n) (Φ : Sq n) :
    rpK A c C *ᵥ rpVec Φ = rpVec (rpH A c C Φ) := by
  rw [rpK, sub_mulVec, add_mulVec, kL_mulVec, kR_mulVec, hA, sum_mulVec']
  simp only [smul_mulVec, kC_mulVec]
  funext p
  simp [rpVec, rpH, Matrix.sum_apply]

omit [Fintype n] in
theorem rpK_symm {A : Sq n} (hA : Aᵀ = A) (c : κ → ℝ) {C : κ → Sq n} (hC : ∀ j, (C j)ᵀ = C j) :
    (rpK A c C)ᵀ = rpK A c C := by
  ext p q
  have a1 : A q.1 p.1 = A p.1 q.1 := congrFun (congrFun hA p.1) q.1
  have a2 : A q.2 p.2 = A p.2 q.2 := congrFun (congrFun hA p.2) q.2
  have c1 : ∀ j, C j q.1 p.1 = C j p.1 q.1 := fun j => congrFun (congrFun (hC j) p.1) q.1
  have c2 : ∀ j, C j q.2 p.2 = C j p.2 q.2 := fun j => congrFun (congrFun (hC j) p.2) q.2
  simp [rpK, kL, kR, kC, Matrix.sum_apply, a1, a2, c1, c2, eq_comm]

omit [DecidableEq n] in
theorem rpVec_dot (Ψ Φ : Sq n) : rpVec Ψ ⬝ᵥ rpVec Φ = (Ψᵀ * Φ).trace := by
  simp only [dotProduct, rpVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    transpose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [Fintype n] [DecidableEq n] in
theorem rpVec_inj {Ψ Φ : Sq n} (h : rpVec Ψ = rpVec Φ) : Ψ = Φ := by
  ext a b
  exact congrFun h (a, b)

/-- **The reflected ground states.** There is a least eigenvalue `e` of the matrix-picture
Hamiltonian; it is attained, it is below every other eigenvalue, and if `Φ` is a ground state then so
are `√(Φ Φᵀ)` and `√(Φᵀ Φ)`. -/
theorem rpGround [Nonempty n] {A : Sq n} (hA : Aᵀ = A) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j)
    {C : κ → Sq n} (hC : ∀ j, (C j)ᵀ = C j) :
    ∃ e : ℝ, (∃ Φ : Sq n, Φ ≠ 0 ∧ rpH A c C Φ = e • Φ) ∧
      (∀ (Φ : Sq n) (E : ℝ), Φ ≠ 0 → rpH A c C Φ = E • Φ → e ≤ E) ∧
      ∀ Φ : Sq n, rpH A c C Φ = e • Φ →
        rpH A c C (leftRoot Φ) = e • leftRoot Φ ∧ rpH A c C (leftRoot Φᵀ) = e • leftRoot Φᵀ := by
  obtain ⟨e, ⟨u, hu, hKu⟩, hlow, heq⟩ := symMinForm (rpK_symm hA c hC)
  have form : ∀ X : Sq n, rpVec X ⬝ᵥ rpK A c C *ᵥ rpVec X = rpE A c C X := by
    intro X
    rw [rpK_mulVec hA, rpVec_dot, rpE]
  have back : ∀ X : Sq n, rpK A c C *ᵥ rpVec X = e • rpVec X → rpH A c C X = e • X := by
    intro X h
    rw [rpK_mulVec hA] at h
    exact rpVec_inj h
  refine ⟨e, ⟨Matrix.of fun a b => u (a, b), ?_, back _ hKu⟩, ?_, ?_⟩
  · intro h
    exact hu (funext fun p => congrFun (congrFun h p.1) p.2)
  · intro Φ E hΦ hE
    have h1 := hlow (rpVec Φ)
    rw [form, rpE, hE, Matrix.mul_smul, trace_smul, smul_eq_mul, rpVec_dot] at h1
    have hpos : 0 < (Φᵀ * Φ).trace := by
      rw [← rpVec_dot]
      exact dotProduct_self_star_pos_iff.mpr fun h => hΦ (rpVec_inj (by rw [h]; rfl))
    exact le_of_mul_le_mul_right h1 hpos
  · intro Φ hΦ
    have hE : rpE A c C Φ = e * (Φᵀ * Φ).trace := by
      rw [rpE, hΦ, Matrix.mul_smul, trace_smul, smul_eq_mul]
    have n1 : rpVec (leftRoot Φ) ⬝ᵥ rpVec (leftRoot Φ) = (Φᵀ * Φ).trace := by
      rw [rpVec_dot, leftRootSym, leftRootSq, trace_mul_comm]
    have n2 : rpVec (leftRoot Φᵀ) ⬝ᵥ rpVec (leftRoot Φᵀ) = (Φᵀ * Φ).trace := by
      rw [rpVec_dot, leftRootSym, leftRootSq, transpose_transpose]
    have l1 := hlow (rpVec (leftRoot Φ))
    have l2 := hlow (rpVec (leftRoot Φᵀ))
    have hrp := rpEnergy A hc C Φ
    rw [form, n1] at l1
    rw [form, n2] at l2
    refine ⟨back _ (heq _ ?_), back _ (heq _ ?_)⟩
    · rw [form, n1]
      linarith
    · rw [form, n2]
      linarith

end Kron

end PartD1

section PartE

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Reflected states: eigen-relations, positivity and non-vanishing

For a real matrix `Φ` the reflected state is `leftRoot Φ = √(Φ Φᵀ)`. It is positive semidefinite and
symmetric, it vanishes only when `Φ` does, and every eigen-relation of `Φ` under left multiplication
passes to it. Averaging a positive semidefinite matrix over a conjugation `X ↦ P X Pᵀ` keeps it
positive semidefinite and nonzero. -/

section ReflectedStates

variable {n : Type} [Fintype n]

/-- A real matrix `Y` with `Y Yᵀ = 0` vanishes. -/
theorem eq_zero_of_mul_transpose {Y : Sq n} (h : Y * Yᵀ = 0) : Y = 0 := by
  ext i j
  have hd : (Y * Yᵀ) i i = 0 := by
    rw [h]
    rfl
  rw [Matrix.mul_apply] at hd
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ Y i k * Yᵀ k i := fun k _ => by
    rw [transpose_apply]
    exact mul_self_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hd j (Finset.mem_univ j)
  rw [transpose_apply] at hz
  exact mul_self_eq_zero.mp hz

theorem leftRoot_posSemidef [DecidableEq n] (Φ : Sq n) : (leftRoot Φ).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- An eigen-relation under left multiplication passes from `Φ` to its left root. -/
theorem leftRoot_left [DecidableEq n] {P Φ : Sq n} {w : ℝ} (h : P * Φ = w • Φ) :
    P * leftRoot Φ = w • leftRoot Φ := by
  have h2 : (P - w • (1 : Sq n)) * (leftRoot Φ * leftRoot Φ) = 0 := by
    rw [leftRootSq, ← Matrix.mul_assoc, Matrix.sub_mul, h, Matrix.smul_mul, Matrix.one_mul,
      sub_self, Matrix.zero_mul]
  have h3 : ((P - w • (1 : Sq n)) * leftRoot Φ) * ((P - w • (1 : Sq n)) * leftRoot Φ)ᵀ = 0 := by
    rw [transpose_mul, leftRootSym, ← Matrix.mul_assoc, Matrix.mul_assoc (P - w • (1 : Sq n)), h2,
      Matrix.zero_mul]
  have h4 := eq_zero_of_mul_transpose h3
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at h4
  exact h4

/-- The same relation read on the other side: the left root is symmetric. -/
theorem leftRoot_right [DecidableEq n] {P Φ : Sq n} {w : ℝ} (h : P * Φ = w • Φ) :
    leftRoot Φ * Pᵀ = w • leftRoot Φ := by
  have h1 := congrArg Matrix.transpose (leftRoot_left h)
  rw [transpose_mul, transpose_smul, leftRootSym] at h1
  exact h1

/-- An eigen-relation of `Φ` under right multiplication passes to the left root of `Φᵀ`. -/
theorem leftRootT_left [DecidableEq n] {Q Φ : Sq n} {w : ℝ} (h : Φ * Qᵀ = w • Φ) :
    Q * leftRoot Φᵀ = w • leftRoot Φᵀ := by
  apply leftRoot_left
  have h1 := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_transpose, transpose_smul] at h1
  exact h1

theorem leftRoot_ne_zero [DecidableEq n] {Φ : Sq n} (h : Φ ≠ 0) : leftRoot Φ ≠ 0 := by
  intro h0
  have h1 : Φ * Φᵀ = 0 := by rw [← leftRootSq, h0, Matrix.mul_zero]
  exact h (eq_zero_of_mul_transpose h1)

theorem psd_conj {X : Sq n} (hX : X.PosSemidef) (P : Sq n) : (P * X * Pᵀ).PosSemidef := by
  have h := hX.mul_mul_conjTranspose_same P
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Averaging over a conjugation keeps a matrix positive semidefinite. -/
theorem psd_conj_add {X : Sq n} (hX : X.PosSemidef) (P : Sq n) : (X + P * X * Pᵀ).PosSemidef :=
  hX.add (psd_conj hX P)

/-- Averaging over a conjugation keeps a nonzero positive semidefinite matrix nonzero. -/
theorem psd_conj_add_ne_zero {X : Sq n} (hX : X.PosSemidef) (h : X ≠ 0) (P : Sq n) :
    X + P * X * Pᵀ ≠ 0 := by
  intro h0
  have t := congrArg Matrix.trace h0
  rw [trace_add, trace_zero] at t
  have t1 := hX.trace_nonneg
  have t2 := (psd_conj hX P).trace_nonneg
  exact h (hX.trace_eq_zero_iff.mp (by linarith))

end ReflectedStates

end PartE

section PartD2

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Mirror tori: rows, halves, the reflection of sites -/

section Rows

variable {m : ℕ} [NeZero m]

/-- Rows `1, …, m` of the `2 m` rows form the left half. -/
def inLb (m : ℕ) (r : ZMod (2 * m)) : Bool := decide (1 ≤ r.val ∧ r.val ≤ m)

theorem val_one_2m : (1 : ZMod (2 * m)).val = 1 := by
  have hm := NeZero.pos m
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

theorem one_ne_zero_2m : (1 : ZMod (2 * m)) ≠ 0 := by
  intro h
  have h1 := congrArg ZMod.val h
  rw [val_one_2m, ZMod.val_zero] at h1
  exact one_ne_zero h1

theorem val_add_one (r : ZMod (2 * m)) :
    (r + 1).val = if r.val + 1 = 2 * m then 0 else r.val + 1 := by
  have hlt := ZMod.val_lt r
  rw [ZMod.val_add, val_one_2m]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem val_one_sub (r : ZMod (2 * m)) :
    (1 - r).val + r.val = 1 ∨ (1 - r).val + r.val = 2 * m + 1 := by
  have h1 := ZMod.val_lt r
  have h2 := ZMod.val_lt (1 - r)
  have h : ((1 - r) + r).val = 1 := by rw [sub_add_cancel, val_one_2m]
  rw [ZMod.val_add] at h
  by_cases hlt : (1 - r).val + r.val < 2 * m
  · left
    rwa [Nat.mod_eq_of_lt hlt] at h
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem inLb_one_sub (r : ZMod (2 * m)) : inLb m (1 - r) = !inLb m r := by
  have h1 := ZMod.val_lt r
  have h2 := ZMod.val_lt (1 - r)
  unfold inLb
  rw [← decide_not, decide_eq_decide]
  rcases val_one_sub r with h | h <;> omega

theorem inLb_cut_hi {r : ZMod (2 * m)} (h1 : inLb m r = true) (h2 : inLb m (r + 1) = false) :
    r = (m : ZMod (2 * m)) := by
  simp only [inLb, decide_eq_true_eq, decide_eq_false_iff_not, val_add_one] at h1 h2
  have hv : r.val = m := by
    split_ifs at h2 <;> omega
  rw [← ZMod.natCast_zmod_val r, hv]

theorem inLb_cut_lo {r : ZMod (2 * m)} (h1 : inLb m r = false) (h2 : inLb m (r + 1) = true) :
    r = 0 := by
  have hlt := ZMod.val_lt r
  simp only [inLb, decide_eq_true_eq, decide_eq_false_iff_not, val_add_one] at h1 h2
  have hv : r.val = 0 := by
    split_ifs at h2 <;> omega
  exact (ZMod.val_eq_zero r).mp hv

/-- Row `m` is in the left half and the row above it is not. -/
theorem inLb_at_m : inLb m (m : ZMod (2 * m)) = true ∧ inLb m ((m : ZMod (2 * m)) + 1) = false := by
  have hm := NeZero.pos m
  have hv : ((m : ℕ) : ZMod (2 * m)).val = m := ZMod.val_natCast_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · simp only [inLb, decide_eq_true_eq, hv]
    omega
  · simp only [inLb, decide_eq_false_iff_not, val_add_one, hv]
    split_ifs <;> omega

end Rows

/-- The conditions on a mirror of the torus with two fixed circles: `nu` is the action of the
reflection on cells, `row` counts zigzag rows (`2 m` of them); the reflection reverses rows and
fixes the cells of rows `0` and `m`. The conditions are stated through the two shifts `dy`, `dz`, so
the mirror may sit at any row. This is the lattice symmetry of Lieb's flux theorem. -/
structure IsMirror {G : Type} [AddCommGroup G] (dy dz : G) (m : ℕ) (nu : G → G)
    (row : G → ZMod (2 * m)) : Prop where
  nu_nu : ∀ g, nu (nu g) = g
  nu_dy : ∀ g, nu (g + dy) = nu g + dy
  nu_dz : ∀ g, nu (g + dz) + dz + dy = nu g
  row_dy : ∀ g, row (g + dy) = row g
  row_dz : ∀ g, row (g + dz) = row g + 1
  row_nu : ∀ g, row (nu g) = -row g
  fix : ∀ g, (row g = 0 ∨ row g = (m : ZMod (2 * m))) → nu g = g

/-- A mirror of the torus: the reflection of cells and the row count, with their conditions. -/
def Mirror {G : Type} [AddCommGroup G] (dy dz : G) (m : ℕ) :=
  {p : (G → G) × (G → ZMod (2 * m)) // IsMirror dy dz m p.1 p.2}

section MirrorSites

variable {G : Type} [AddCommGroup G] {dy dz : G} {m : ℕ}

/-- The action of the reflection on cells. -/
def Mirror.nu (M : Mirror dy dz m) : G → G := M.val.1

/-- The row of a cell. -/
def Mirror.row (M : Mirror dy dz m) : G → ZMod (2 * m) := M.val.2

theorem Mirror.nu_nu (M : Mirror dy dz m) (g : G) : M.nu (M.nu g) = g := M.property.nu_nu g

theorem Mirror.nu_dy (M : Mirror dy dz m) (g : G) : M.nu (g + dy) = M.nu g + dy :=
  M.property.nu_dy g

theorem Mirror.nu_dz (M : Mirror dy dz m) (g : G) : M.nu (g + dz) + dz + dy = M.nu g :=
  M.property.nu_dz g

theorem Mirror.row_dy (M : Mirror dy dz m) (g : G) : M.row (g + dy) = M.row g :=
  M.property.row_dy g

theorem Mirror.row_dz (M : Mirror dy dz m) (g : G) : M.row (g + dz) = M.row g + 1 :=
  M.property.row_dz g

theorem Mirror.row_nu (M : Mirror dy dz m) (g : G) : M.row (M.nu g) = -M.row g :=
  M.property.row_nu g

theorem Mirror.fix (M : Mirror dy dz m) (g : G)
    (h : M.row g = 0 ∨ M.row g = (m : ZMod (2 * m))) : M.nu g = g :=
  M.property.fix g h

theorem Mirror.row_nsmul (M : Mirror dy dz m) (g : G) (k : ℕ) :
    M.row (g + k • dz) = M.row g + (k : ZMod (2 * m)) := by
  induction k with
  | zero => rw [zero_nsmul, add_zero, Nat.cast_zero, add_zero]
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, M.row_dz, ih, Nat.cast_succ, add_assoc]

theorem Mirror.row_sub_nsmul (M : Mirror dy dz m) (g : G) (k : ℕ) :
    M.row (g - k • dz) = M.row g - (k : ZMod (2 * m)) := by
  have h := M.row_nsmul (g - k • dz) k
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The shifts of a mirror torus are not trivial: `dz` moves one row up. -/
theorem Mirror.dz_ne [NeZero m] (M : Mirror dy dz m) : dz ≠ 0 := by
  intro h
  have h2 : (0 : G) + dz = 0 := by rw [h, add_zero]
  have h1 := M.row_dz 0
  rw [h2] at h1
  exact one_ne_zero_2m (left_eq_add.mp h1)

theorem Mirror.dyz_ne [NeZero m] (M : Mirror dy dz m) : dy + dz ≠ 0 := by
  intro h
  have h2 : (0 : G) + dy + dz = 0 := by rw [add_assoc, h, add_zero]
  have h1 := M.row_dz (0 + dy)
  rw [h2, M.row_dy] at h1
  exact one_ne_zero_2m (left_eq_add.mp h1)

/-- The data of the mirror moved up by `k` rows satisfy the conditions of a mirror. -/
theorem Mirror.shift_isMirror (M : Mirror dy dz m) (k : ℕ) :
    IsMirror dy dz m (fun g => M.nu (g - k • dz) + k • dz)
      (fun g => M.row g - (k : ZMod (2 * m))) where
  nu_nu g := by
    rw [add_sub_cancel_right, M.nu_nu, sub_add_cancel]
  nu_dy g := by
    rw [add_sub_right_comm, M.nu_dy, add_right_comm]
  nu_dz g := by
    rw [add_sub_right_comm, ← M.nu_dz (g - k • dz)]
    abel
  row_dy g := by
    rw [M.row_dy]
  row_dz g := by
    rw [M.row_dz, sub_add_eq_add_sub]
  row_nu g := by
    rw [M.row_nsmul, M.row_nu, M.row_sub_nsmul, add_sub_cancel_right]
  fix g h := by
    rw [M.fix (g - k • dz) (by rw [M.row_sub_nsmul]; exact h), sub_add_cancel]

/-- The same mirror moved up by `k` rows. -/
def Mirror.shift (M : Mirror dy dz m) (k : ℕ) : Mirror dy dz m :=
  ⟨(fun g => M.nu (g - k • dz) + k • dz, fun g => M.row g - (k : ZMod (2 * m))),
    M.shift_isMirror k⟩

theorem Mirror.shift_row (M : Mirror dy dz m) (k : ℕ) (g : G) :
    (M.shift k).row g = M.row g - (k : ZMod (2 * m)) := rfl

/-- Every cell lies in row `m` of a shifted mirror. -/
theorem Mirror.exists_shift [NeZero m] (M : Mirror dy dz m) (g : G) :
    ∃ k : ℕ, (M.shift k).row g = (m : ZMod (2 * m)) := by
  refine ⟨(M.row g - (m : ZMod (2 * m))).val, ?_⟩
  rw [M.shift_row, ZMod.natCast_zmod_val, sub_sub_cancel]

/-- The reflection of sites: it exchanges the two sublattices. -/
def Mirror.theta (M : Mirror dy dz m) (u : Site G) : Site G :=
  if u.1 then (false, M.nu u.2 + dz + dy) else (true, M.nu u.2 + dz)

theorem Mirror.theta_theta (M : Mirror dy dz m) (u : Site G) : M.theta (M.theta u) = u := by
  obtain ⟨b, g⟩ := u
  cases b
  · refine Prod.ext rfl ?_
    change M.nu (M.nu g + dz) + dz + dy = g
    rw [M.nu_dz, M.nu_nu]
  · refine Prod.ext rfl ?_
    change M.nu (M.nu g + dz + dy) + dz = g
    rw [M.nu_dy, add_right_comm, M.nu_dz, M.nu_nu]

theorem Mirror.row_theta (M : Mirror dy dz m) (u : Site G) :
    M.row (M.theta u).2 = 1 - M.row u.2 := by
  obtain ⟨b, g⟩ := u
  cases b
  · change M.row (M.nu g + dz) = 1 - M.row g
    rw [M.row_dz, M.row_nu]
    ring
  · change M.row (M.nu g + dz + dy) = 1 - M.row g
    rw [M.row_dy, M.row_dz, M.row_nu]
    ring

/-- Membership of a site in the left half. -/
def Mirror.inL (M : Mirror dy dz m) (u : Site G) : Bool := inLb m (M.row u.2)

theorem Mirror.inL_theta [NeZero m] (M : Mirror dy dz m) (u : Site G) :
    M.inL (M.theta u) = !M.inL u := by
  rw [Mirror.inL, M.row_theta, inLb_one_sub]
  rfl

theorem Mirror.theta_eq_iff (M : Mirror dy dz m) (u w : Site G) : M.theta u = w ↔ u = M.theta w :=
  ⟨fun h => by rw [← h, M.theta_theta], fun h => by rw [h, M.theta_theta]⟩

/-- Sites of the left half. -/
abbrev LSite (M : Mirror dy dz m) := {u : Site G // M.inL u = true}

end MirrorSites

end PartD2

section PartD3

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Evaluation of the Pauli operators on configurations -/

section Eval

variable {ι : Type} [DecidableEq ι]

theorem phase_xor (a b : Bool) : phase (xor a b) = phase a * phase b := by
  cases a <;> cases b <;> simp [phase]

theorem sx_apply (j : ι) (f : Fock ι) (s : ι → Bool) : sx j f s = f (bitFlip j s) := rfl

omit [DecidableEq ι] in
theorem sz_apply (j : ι) (f : Fock ι) (s : ι → Bool) : sz j f s = (phase (s j) : ℂ) * f s := rfl

theorem sy_apply (j : ι) (f : Fock ι) (s : ι → Bool) :
    sy j f s = -(Complex.I * (phase (s j) : ℂ)) * f (bitFlip j s) := by
  change Complex.I * ((phase (bitFlip j s j) : ℂ) * f (bitFlip j s)) = _
  have e : bitFlip j s j = !(s j) := by simp [bitFlip]
  rw [e, phaseNot, Complex.ofReal_neg]
  ring

theorem bondX_apply (u u' : ι) (f : Fock ι) (s : ι → Bool) :
    (sigma 0 u * sigma 0 u') f s = f (bitFlip u' (bitFlip u s)) := rfl

theorem bondY_apply {u u' : ι} (h : u ≠ u') (f : Fock ι) (s : ι → Bool) :
    (sigma 1 u * sigma 1 u') f s =
      -((phase (s u) : ℂ) * (phase (s u') : ℂ)) * f (bitFlip u' (bitFlip u s)) := by
  change sy u (sy u' f) s = _
  rw [sy_apply, sy_apply]
  have e : bitFlip u s u' = s u' := by simp [bitFlip, Ne.symm h]
  rw [e]
  linear_combination ((phase (s u) : ℂ) * (phase (s u') : ℂ) * f (bitFlip u' (bitFlip u s))) *
    Complex.I_mul_I

theorem bondZ_apply (u u' : ι) (f : Fock ι) (s : ι → Bool) :
    (sigma 2 u * sigma 2 u') f s = (phase (s u) : ℂ) * (phase (s u') : ℂ) * f s := by
  change (phase (s u) : ℂ) * ((phase (s u') : ℂ) * f s) = _
  ring

end Eval

/-! ## Monomial matrices -/

section Mono

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix sending the basis vector `π a` to `c a` times the basis vector `a` (acting on
functions: `(mm c π * Φ) a = c a * Φ (π a)`). -/
def mm (c : n → ℝ) (π : n → n) : Sq n := Matrix.of fun a a' => if π a = a' then c a else 0

theorem mm_mul (c : n → ℝ) (π : n → n) (Φ : Sq n) (a b : n) :
    (mm c π * Φ) a b = c a * Φ (π a) b := by
  simp [mm, Matrix.mul_apply]

theorem mul_mmT (c : n → ℝ) (π : n → n) (Φ : Sq n) (a b : n) :
    (Φ * (mm c π)ᵀ) a b = c b * Φ a (π b) := by
  simp [mm, Matrix.mul_apply, mul_comm]

end Mono

/-! ## The two halves of a configuration and the twisted matrix picture -/

section Split

variable {G : Type} [AddCommGroup G] [DecidableEq G] {dy dz : G} {m : ℕ} [NeZero m]

def cfgA (M : Mirror dy dz m) (s : Site G → Bool) : LSite M → Bool := fun v => s v.val

def cfgB (M : Mirror dy dz m) (ε : Bool) (s : Site G → Bool) : LSite M → Bool :=
  fun v => xor ε (s (M.theta v.val))

def glue (M : Mirror dy dz m) (ε : Bool) (a b : LSite M → Bool) : Site G → Bool := fun u =>
  if h : M.inL u = true then a ⟨u, h⟩
  else xor ε (b ⟨M.theta u, by rw [M.inL_theta]; simpa using h⟩)

omit [DecidableEq G] in
theorem cfgA_glue (M : Mirror dy dz m) (ε : Bool) (a b : LSite M → Bool) :
    cfgA M (glue M ε a b) = a := by
  funext v
  simp [cfgA, glue, v.property]

omit [DecidableEq G] in
theorem cfgB_glue (M : Mirror dy dz m) (ε : Bool) (a b : LSite M → Bool) :
    cfgB M ε (glue M ε a b) = b := by
  funext v
  have h : ¬ M.inL (M.theta v.val) = true := by
    rw [M.inL_theta, v.property]
    simp
  simp only [cfgB, glue, dif_neg h]
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  congr 1
  exact Subtype.ext (M.theta_theta v.val)

omit [DecidableEq G] in
theorem glue_cfg (M : Mirror dy dz m) (ε : Bool) (s : Site G → Bool) :
    glue M ε (cfgA M s) (cfgB M ε s) = s := by
  funext u
  by_cases h : M.inL u = true
  · simp [glue, cfgA, h]
  · simp only [glue, dif_neg h, cfgB, M.theta_theta]
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Flip of the spin at site `u` in a left-half configuration (nothing happens if `u` is not in the
left half). -/
def flipL (M : Mirror dy dz m) (u : Site G) (a : LSite M → Bool) : LSite M → Bool :=
  fun v => if v.val = u then !(a v) else a v

/-- The sign of the spin at site `u` in a left-half configuration (`1` if `u` is not in the left
half). -/
def phL (M : Mirror dy dz m) (u : Site G) (a : LSite M → Bool) : ℝ :=
  if h : M.inL u = true then phase (a ⟨u, h⟩) else 1

omit [NeZero m] in
theorem cfgA_flip (M : Mirror dy dz m) (u : Site G) (s : Site G → Bool) :
    cfgA M (bitFlip u s) = flipL M u (cfgA M s) := rfl

omit [NeZero m] in
theorem cfgB_flip (M : Mirror dy dz m) (ε : Bool) (u : Site G) (s : Site G → Bool) :
    cfgB M ε (bitFlip u s) = flipL M (M.theta u) (cfgB M ε s) := by
  funext v
  simp only [cfgB, bitFlip, flipL, M.theta_eq_iff]
  split_ifs <;> simp

omit [NeZero m] in
theorem flipL_out (M : Mirror dy dz m) {u : Site G} (h : M.inL u = false)
    (a : LSite M → Bool) : flipL M u a = a := by
  funext v
  have hne : v.val ≠ u := fun e => by
    rw [← e, v.property] at h
    exact Bool.noConfusion h
  simp [flipL, hne]

omit [NeZero m] [DecidableEq G] in
theorem phL_out (M : Mirror dy dz m) {u : Site G} (h : M.inL u = false)
    (a : LSite M → Bool) : phL M u a = 1 := by
  simp [phL, h]

omit [NeZero m] in
theorem phL_flip_ne (M : Mirror dy dz m) {u w : Site G} (h : u ≠ w) (a : LSite M → Bool) :
    phL M u (flipL M w a) = phL M u a := by
  unfold phL
  split_ifs with hu
  · simp [flipL, h]
  · rfl

omit [NeZero m] in
theorem phL_flip_self (M : Mirror dy dz m) {u : Site G} (h : M.inL u = true)
    (a : LSite M → Bool) : phL M u (flipL M u a) = -phL M u a := by
  simp [phL, h, flipL]

omit [NeZero m] [DecidableEq G] in
theorem phL_sq (M : Mirror dy dz m) (u : Site G) (a : LSite M → Bool) :
    phL M u a * phL M u a = 1 := by
  unfold phL
  split_ifs <;> simp

omit [DecidableEq G] in
theorem phase_site (M : Mirror dy dz m) (ε : Bool) (u : Site G) (s : Site G → Bool) :
    phase (s u) = phL M u (cfgA M s) * (if M.inL u = true then 1 else phase ε) *
      phL M (M.theta u) (cfgB M ε s) := by
  by_cases h : M.inL u = true
  · have ht : M.inL (M.theta u) = false := by rw [M.inL_theta, h]; rfl
    rw [phL_out M ht, if_pos h]
    simp [phL, h, cfgA]
  · have ht : M.inL (M.theta u) = true := by rw [M.inL_theta]; simpa using h
    have hf : M.inL u = false := by simpa using h
    rw [phL_out M hf, if_neg h]
    simp only [phL, dif_pos ht, cfgB, M.theta_theta, phase_xor]
    rw [one_mul, ← mul_assoc, phaseSq, one_mul]

variable [Fintype G]

/-- The phase `i ^ (number of down spins)` of a left-half configuration. -/
def tw (M : Mirror dy dz m) (b : LSite M → Bool) : ℂ := ∏ v, if b v then Complex.I else 1

omit [NeZero m] in
theorem tw_flip (M : Mirror dy dz m) (u : Site G) (b : LSite M → Bool) :
    tw M (flipL M u b) = tw M b * (if M.inL u = true then Complex.I * (phL M u b : ℂ) else 1) := by
  by_cases h : M.inL u = true
  · rw [if_pos h]
    unfold tw
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨u, h⟩ : LSite M)),
      ← Finset.mul_prod_erase Finset.univ (fun v => if b v then Complex.I else 1)
        (Finset.mem_univ (⟨u, h⟩ : LSite M))]
    have rest : ∏ v ∈ Finset.univ.erase (⟨u, h⟩ : LSite M),
        (if flipL M u b v then Complex.I else 1) =
        ∏ v ∈ Finset.univ.erase (⟨u, h⟩ : LSite M), (if b v then Complex.I else 1) := by
      refine Finset.prod_congr rfl fun v hv => ?_
      have hne : v.val ≠ u := fun e => (Finset.mem_erase.mp hv).1 (Subtype.ext e)
      simp [flipL, hne]
    rw [rest]
    have head : (if flipL M u b ⟨u, h⟩ then Complex.I else (1 : ℂ)) =
        (if b ⟨u, h⟩ then Complex.I else 1) * (Complex.I * (phL M u b : ℂ)) := by
      cases hb : b ⟨u, h⟩ <;> simp [flipL, phL, h, hb, phase]
    rw [head]
    ring
  · have hf : M.inL u = false := by simpa using h
    rw [if_neg h, flipL_out M hf, mul_one]

omit [NeZero m] [DecidableEq G] in
theorem tw_unit (M : Mirror dy dz m) (b : LSite M → Bool) :
    tw M b = 1 ∨ tw M b = Complex.I ∨ tw M b = -1 ∨ tw M b = -Complex.I := by
  unfold tw
  refine Finset.prod_induction _
    (fun w : ℂ => w = 1 ∨ w = Complex.I ∨ w = -1 ∨ w = -Complex.I) ?_ (Or.inl rfl) ?_
  · rintro a c (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> simp
  · intro v _
    cases b v <;> simp

/-- The real twist `(-1) ^ ⌊(number of down spins) / 2⌋`. -/
def twist (M : Mirror dy dz m) (b : LSite M → Bool) : ℝ := (tw M b).re + (tw M b).im

omit [NeZero m] [DecidableEq G] in
theorem twist_sq (M : Mirror dy dz m) (b : LSite M → Bool) : twist M b * twist M b = 1 := by
  unfold twist
  rcases tw_unit M b with h | h | h | h <;> simp [h]

omit [NeZero m] [DecidableEq G] in
theorem twist_scale (M : Mirror dy dz m) {b b' : LSite M → Bool} {r : ℝ}
    (h : tw M b' = tw M b * (r : ℂ)) : twist M b' = twist M b * r := by
  unfold twist
  rw [h]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

omit [NeZero m] in
/-- Flipping two different sites of the left half multiplies the twist by minus the product of
their signs. -/
theorem twist_flip2 (M : Mirror dy dz m) {u w : Site G} (hu : M.inL u = true)
    (hw : M.inL w = true) (hne : u ≠ w) (b : LSite M → Bool) :
    twist M (flipL M w (flipL M u b)) = twist M b * -(phL M u b * phL M w b) := by
  apply twist_scale
  rw [tw_flip, tw_flip, if_pos hu, if_pos hw, phL_flip_ne M (Ne.symm hne)]
  push_cast
  linear_combination (tw M b * (phL M u b : ℂ) * (phL M w b : ℂ)) * Complex.I_mul_I

/-- The state of the spin system attached to a real matrix: rows are configurations of the left
half, columns are (twisted) configurations of the mirror half. -/
def rpT (M : Mirror dy dz m) (ε : Bool) (Φ : Sq (LSite M → Bool)) : Fock (Site G) :=
  fun s => ((twist M (cfgB M ε s) * Φ (cfgA M s) (cfgB M ε s) : ℝ) : ℂ)

omit [NeZero m] [DecidableEq G] in
theorem rpT_apply (M : Mirror dy dz m) (ε : Bool) (Φ : Sq (LSite M → Bool)) (s : Site G → Bool) :
    rpT M ε Φ s = ((twist M (cfgB M ε s) * Φ (cfgA M s) (cfgB M ε s) : ℝ) : ℂ) := rfl

omit [DecidableEq G] in
theorem rpT_inj (M : Mirror dy dz m) (ε : Bool) {Φ Ψ : Sq (LSite M → Bool)}
    (h : rpT M ε Φ = rpT M ε Ψ) : Φ = Ψ := by
  ext a b
  have e := congrFun h (glue M ε a b)
  rw [rpT_apply, rpT_apply, cfgA_glue, cfgB_glue] at e
  have e' : twist M b * Φ a b = twist M b * Ψ a b := by exact_mod_cast e
  have hne : twist M b ≠ 0 := fun h0 => by
    have := twist_sq M b
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hne e'

omit [DecidableEq G] in
theorem rpT_surj (M : Mirror dy dz m) (ε : Bool) (f : Fock (Site G)) (hf : ∀ s, (f s).im = 0) :
    ∃ Φ : Sq (LSite M → Bool), rpT M ε Φ = f := by
  refine ⟨Matrix.of fun a b => twist M b * (f (glue M ε a b)).re, ?_⟩
  funext s
  rw [rpT_apply, Matrix.of_apply, glue_cfg, ← mul_assoc, twist_sq, one_mul]
  exact Complex.ext rfl (by simp [hf s])

end Split

end PartD3

section PartD4

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Bond terms in the matrix picture -/

section BondM

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {dy dz : G} {m : ℕ}

theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

def swapXY (c : Fin 3) : Fin 3 := if c = 0 then 1 else if c = 1 then 0 else 2

theorem swapXY_swapXY (c : Fin 3) : swapXY (swapXY c) = c := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [swapXY]

def bondMX (M : Mirror dy dz m) (u u' : Site G) : Sq (LSite M → Bool) :=
  mm (fun _ => 1) (fun a => flipL M u' (flipL M u a))

def bondMY (M : Mirror dy dz m) (u u' : Site G) : Sq (LSite M → Bool) :=
  mm (fun a => -(phL M u a * phL M u' a)) (fun a => flipL M u' (flipL M u a))

def bondMZ (M : Mirror dy dz m) (u u' : Site G) : Sq (LSite M → Bool) :=
  mm (fun a => phL M u a * phL M u' a) id

/-- The real matrix of the bond term of type `c` between two sites of the left half. -/
def bondM (M : Mirror dy dz m) (c : Fin 3) (u u' : Site G) : Sq (LSite M → Bool) :=
  if c = 0 then bondMX M u u' else if c = 1 then bondMY M u u' else bondMZ M u u'

/-- The diagonal matrix of the sign of the spin at a site of the left half. -/
def zM (M : Mirror dy dz m) (u : Site G) : Sq (LSite M → Bool) := mm (phL M u) id

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
theorem mm_symm {n : Type} [DecidableEq n] {c : n → ℝ} {π : n → n} (hπ : ∀ a, π (π a) = a)
    (hc : ∀ a, c (π a) = c a) : (mm c π)ᵀ = mm c π := by
  ext a a'
  simp only [mm, transpose_apply, of_apply]
  by_cases h : π a = a'
  · have h' : π a' = a := by rw [← h, hπ]
    rw [if_pos h, if_pos h', ← h, hc]
  · have h' : ¬ π a' = a := fun e => h (by rw [← e, hπ])
    rw [if_neg h, if_neg h']

omit [Fintype G] in
theorem flipL_flipL (M : Mirror dy dz m) (u : Site G) (a : LSite M → Bool) :
    flipL M u (flipL M u a) = a := by
  funext v
  by_cases h : v.val = u <;> simp [flipL, h]

omit [Fintype G] in
theorem flipL_comm (M : Mirror dy dz m) (u w : Site G) (a : LSite M → Bool) :
    flipL M u (flipL M w a) = flipL M w (flipL M u a) := by
  funext v
  simp only [flipL]
  split_ifs <;> rfl

theorem bondM_symm (M : Mirror dy dz m) (c : Fin 3) {u u' : Site G} (hu : M.inL u = true)
    (hu' : M.inL u' = true) (hne : u ≠ u') : (bondM M c u u')ᵀ = bondM M c u u' := by
  have inv : ∀ a : LSite M → Bool, flipL M u' (flipL M u (flipL M u' (flipL M u a))) = a := by
    intro a
    rw [flipL_comm M u u', flipL_flipL, flipL_flipL]
  rcases fin3_cases c with rfl | rfl | rfl
  · exact mm_symm inv fun _ => rfl
  · refine mm_symm inv fun a => ?_
    change -(phL M u (flipL M u' (flipL M u a)) * phL M u' (flipL M u' (flipL M u a))) = _
    rw [phL_flip_ne M hne, phL_flip_self M hu, phL_flip_self M hu', phL_flip_ne M (Ne.symm hne)]
    ring
  · exact mm_symm (fun _ => rfl) fun _ => rfl

theorem bondM_comm (M : Mirror dy dz m) (c : Fin 3) (u u' : Site G) :
    bondM M c u' u = bondM M c u u' := by
  rcases fin3_cases c with rfl | rfl | rfl
  · change mm _ _ = mm _ _
    congr 1
    funext a
    exact flipL_comm M u u' a
  · change mm _ _ = mm _ _
    congr 1
    · funext a
      rw [mul_comm]
    · funext a
      exact flipL_comm M u u' a
  · change mm _ _ = mm _ _
    congr 1
    funext a
    rw [mul_comm]

variable [NeZero m]

theorem bond_LL (M : Mirror dy dz m) (ε : Bool) (c : Fin 3) {u u' : Site G}
    (hu : M.inL u = true) (hu' : M.inL u' = true) (hne : u ≠ u') (Φ : Sq (LSite M → Bool)) :
    (sigma c u * sigma c u') (rpT M ε Φ) = rpT M ε (bondM M c u u' * Φ) := by
  have tu : M.inL (M.theta u) = false := by rw [M.inL_theta, hu]; rfl
  have tu' : M.inL (M.theta u') = false := by rw [M.inL_theta, hu']; rfl
  funext s
  rcases fin3_cases c with rfl | rfl | rfl
  · rw [bondX_apply, rpT_apply, rpT_apply, cfgA_flip, cfgA_flip, cfgB_flip, cfgB_flip,
      flipL_out M tu, flipL_out M tu']
    change _ = (((twist M (cfgB M ε s) * (bondMX M u u' * Φ) (cfgA M s) (cfgB M ε s) : ℝ)) : ℂ)
    rw [bondMX, mm_mul, one_mul]
  · rw [bondY_apply hne, rpT_apply, rpT_apply, cfgA_flip, cfgA_flip, cfgB_flip, cfgB_flip,
      flipL_out M tu, flipL_out M tu', phase_site M ε u s, phase_site M ε u' s, phL_out M tu,
      phL_out M tu', if_pos hu, if_pos hu']
    change _ = (((twist M (cfgB M ε s) * (bondMY M u u' * Φ) (cfgA M s) (cfgB M ε s) : ℝ)) : ℂ)
    rw [bondMY, mm_mul]
    push_cast
    ring
  · rw [bondZ_apply, rpT_apply, rpT_apply, phase_site M ε u s, phase_site M ε u' s, phL_out M tu,
      phL_out M tu', if_pos hu, if_pos hu']
    change _ = (((twist M (cfgB M ε s) * (bondMZ M u u' * Φ) (cfgA M s) (cfgB M ε s) : ℝ)) : ℂ)
    rw [bondMZ, mm_mul]
    push_cast
    simp only [id]
    ring

theorem bond_RR (M : Mirror dy dz m) (ε : Bool) (c : Fin 3) {u u' : Site G}
    (hu : M.inL u = false) (hu' : M.inL u' = false) (hne : u ≠ u') (Φ : Sq (LSite M → Bool)) :
    (sigma c u * sigma c u') (rpT M ε Φ) =
      rpT M ε (Φ * (bondM M (swapXY c) (M.theta u) (M.theta u'))ᵀ) := by
  have tu : M.inL (M.theta u) = true := by rw [M.inL_theta, hu]; rfl
  have tu' : M.inL (M.theta u') = true := by rw [M.inL_theta, hu']; rfl
  have tne : M.theta u ≠ M.theta u' := fun e => hne (by rw [← M.theta_theta u, e, M.theta_theta])
  have nu : ¬ M.inL u = true := by simp [hu]
  have nu' : ¬ M.inL u' = true := by simp [hu']
  funext s
  have e1 : ((phL M (M.theta u) (cfgB M ε s) : ℝ) : ℂ) * (phL M (M.theta u) (cfgB M ε s) : ℝ) = 1 := by
    exact_mod_cast phL_sq M (M.theta u) (cfgB M ε s)
  have e2 : ((phL M (M.theta u') (cfgB M ε s) : ℝ) : ℂ) * (phL M (M.theta u') (cfgB M ε s) : ℝ) = 1 := by
    exact_mod_cast phL_sq M (M.theta u') (cfgB M ε s)
  have e3 : ((phase ε : ℝ) : ℂ) * (phase ε : ℝ) = 1 := by exact_mod_cast phaseSq ε
  rcases fin3_cases c with rfl | rfl | rfl
  · rw [bondX_apply, rpT_apply, rpT_apply, cfgA_flip, cfgA_flip, cfgB_flip, cfgB_flip,
      flipL_out M hu, flipL_out M hu', twist_flip2 M tu tu' tne]
    change _ = (((twist M (cfgB M ε s) *
      (Φ * (bondMY M (M.theta u) (M.theta u'))ᵀ) (cfgA M s) (cfgB M ε s) : ℝ)) : ℂ)
    rw [bondMY, mul_mmT]
    push_cast
    ring
  · rw [bondY_apply hne, rpT_apply, rpT_apply, cfgA_flip, cfgA_flip, cfgB_flip, cfgB_flip,
      flipL_out M hu, flipL_out M hu', twist_flip2 M tu tu' tne, phase_site M ε u s,
      phase_site M ε u' s, phL_out M hu, phL_out M hu', if_neg nu, if_neg nu']
    change _ = (((twist M (cfgB M ε s) *
      (Φ * (bondMX M (M.theta u) (M.theta u'))ᵀ) (cfgA M s) (cfgB M ε s) : ℝ)) : ℂ)
    rw [bondMX, mul_mmT]
    push_cast
    linear_combination
      ((twist M (cfgB M ε s) : ℂ) *
        (Φ (cfgA M s) (flipL M (M.theta u') (flipL M (M.theta u) (cfgB M ε s))) : ℂ)) *
      (((phL M (M.theta u) (cfgB M ε s) : ℝ) : ℂ) ^ 2 *
          ((phL M (M.theta u') (cfgB M ε s) : ℝ) : ℂ) ^ 2 * e3 +
        ((phL M (M.theta u') (cfgB M ε s) : ℝ) : ℂ) ^ 2 * e1 + e2)
  · rw [bondZ_apply, rpT_apply, rpT_apply, phase_site M ε u s, phase_site M ε u' s,
      phL_out M hu, phL_out M hu', if_neg nu, if_neg nu']
    change _ = (((twist M (cfgB M ε s) *
      (Φ * (bondMZ M (M.theta u) (M.theta u'))ᵀ) (cfgA M s) (cfgB M ε s) : ℝ)) : ℂ)
    rw [bondMZ, mul_mmT]
    push_cast
    simp only [id]
    linear_combination
      ((twist M (cfgB M ε s) : ℂ) * (Φ (cfgA M s) (cfgB M ε s) : ℂ) *
        ((phL M (M.theta u) (cfgB M ε s) : ℝ) : ℂ) *
        ((phL M (M.theta u') (cfgB M ε s) : ℝ) : ℂ)) * e3

theorem bond_cut (M : Mirror dy dz m) (ε : Bool) {u : Site G} (hu : M.inL u = true)
    (Φ : Sq (LSite M → Bool)) :
    (sigma 2 u * sigma 2 (M.theta u)) (rpT M ε Φ) =
      rpT M ε (phase ε • (zM M u * Φ * (zM M u)ᵀ)) := by
  have tu : M.inL (M.theta u) = false := by rw [M.inL_theta, hu]; rfl
  have ntu : ¬ M.inL (M.theta u) = true := by simp [tu]
  funext s
  rw [bondZ_apply, rpT_apply, rpT_apply, phase_site M ε u s, phase_site M ε (M.theta u) s,
    M.theta_theta, phL_out M tu (cfgA M s), phL_out M tu (cfgB M ε s), if_pos hu, if_neg ntu,
    Matrix.smul_apply, zM, mul_mmT, mm_mul]
  push_cast
  simp only [id, smul_eq_mul]
  push_cast
  ring

theorem bond_cut' (M : Mirror dy dz m) (ε : Bool) {u : Site G} (hu : M.inL u = true)
    (Φ : Sq (LSite M → Bool)) :
    (sigma 2 (M.theta u) * sigma 2 u) (rpT M ε Φ) =
      rpT M ε (phase ε • (zM M u * Φ * (zM M u)ᵀ)) := by
  rw [← bond_cut M ε hu]
  funext s
  rw [bondZ_apply, bondZ_apply]
  ring

end BondM

end PartD4

section PartD5

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Kitaev's Hamiltonian in the matrix picture -/

section Ham

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {dy dz : G} {m : ℕ}

omit [DecidableEq G] [Fintype G] in
theorem rpLocA (g : G) (c : Fin 3) :
    locA dy (g, c) = (false, if c = 1 then g + dy else g) := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [locA, endA]

omit [DecidableEq G] [Fintype G] in
theorem rpLocB (g : G) (c : Fin 3) :
    locB dz (g, c) = (true, if c = 2 then g + dz else g) := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [locB, endB]

omit [DecidableEq G] [Fintype G] in
theorem rpLoc_ne (e : Bond G) : locA dy e ≠ locB dz e :=
  fun h => Bool.noConfusion (congrArg Prod.fst h)

/-- The mirror image of a bond: x and y bonds are exchanged, z bonds go to z bonds. -/
def Mirror.mu (M : Mirror dy dz m) (e : Bond G) : Bond G :=
  if e.2 = 0 then (M.nu e.1 + dz, 1) else if e.2 = 1 then (M.nu e.1 + dy + dz, 0)
  else (M.nu e.1, 2)

omit [DecidableEq G] [Fintype G] in
theorem Mirror.mu_type (M : Mirror dy dz m) (e : Bond G) : (M.mu e).2 = swapXY e.2 := by
  obtain ⟨g, c⟩ := e
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [Mirror.mu, swapXY]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.mu_x (M : Mirror dy dz m) (g : G) : M.mu (g, 0) = (M.nu g + dz, 1) := by
  simp [Mirror.mu]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.mu_y (M : Mirror dy dz m) (g : G) : M.mu (g, 1) = (M.nu g + dy + dz, 0) := by
  simp [Mirror.mu]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.mu_z (M : Mirror dy dz m) (g : G) : M.mu (g, 2) = (M.nu g, 2) := by
  simp [Mirror.mu]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.mu_locA (M : Mirror dy dz m) (e : Bond G) :
    locA dy (M.mu e) = M.theta (locB dz e) := by
  obtain ⟨g, c⟩ := e
  rcases fin3_cases c with rfl | rfl | rfl
  · rw [M.mu_x, rpLocA, rpLocB]
    simp [Mirror.theta]
  · rw [M.mu_y, rpLocA, rpLocB]
    simp [Mirror.theta, add_right_comm]
  · rw [M.mu_z, rpLocA, rpLocB]
    simp [Mirror.theta, M.nu_dz]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.mu_locB (M : Mirror dy dz m) (e : Bond G) :
    locB dz (M.mu e) = M.theta (locA dy e) := by
  obtain ⟨g, c⟩ := e
  rcases fin3_cases c with rfl | rfl | rfl
  · rw [M.mu_x, rpLocA, rpLocB]
    simp [Mirror.theta]
  · rw [M.mu_y, rpLocA, rpLocB]
    simp [Mirror.theta, M.nu_dy]
  · rw [M.mu_z, rpLocA, rpLocB]
    simp [Mirror.theta]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.mu_mu (M : Mirror dy dz m) (e : Bond G) : M.mu (M.mu e) = e := by
  obtain ⟨g, c⟩ := e
  rcases fin3_cases c with rfl | rfl | rfl
  · rw [M.mu_x, M.mu_y, add_right_comm, M.nu_dz, M.nu_nu]
  · rw [M.mu_y, M.mu_x, add_right_comm, M.nu_dy, add_right_comm, M.nu_dz, M.nu_nu]
  · rw [M.mu_z, M.mu_z, M.nu_nu]

def Mirror.muEquiv (M : Mirror dy dz m) : Bond G ≃ Bond G :=
  ⟨M.mu, M.mu, M.mu_mu, M.mu_mu⟩

/-- The left-half part of the Hamiltonian as a real symmetric matrix. -/
def rpA (M : Mirror dy dz m) (x y z : ℝ) : Sq (LSite M → Bool) :=
  ∑ e : Bond G, if M.inL (locA dy e) = true ∧ M.inL (locB dz e) = true then
    couplings x y z e.2 • -(bondM M e.2 (locA dy e) (locB dz e)) else 0

/-- The mirror-half part of the Hamiltonian, acting on the column index. -/
def rpAR (M : Mirror dy dz m) (x y z : ℝ) : Sq (LSite M → Bool) :=
  ∑ e : Bond G, if M.inL (locA dy e) = false ∧ M.inL (locB dz e) = false then
    couplings x y z e.2 •
      -(bondM M (swapXY e.2) (M.theta (locA dy e)) (M.theta (locB dz e)))ᵀ else 0

/-- The weight of a bond that crosses the mirror (zero for the other bonds). -/
def cutC (M : Mirror dy dz m) (ε : Bool) (x y z : ℝ) (e : Bond G) : ℝ :=
  if M.inL (locA dy e) = M.inL (locB dz e) then 0 else phase ε * couplings x y z e.2

/-- The sign matrix at the left end of a bond that crosses the mirror. -/
def cutZ (M : Mirror dy dz m) (e : Bond G) : Sq (LSite M → Bool) :=
  zM M (if M.inL (locA dy e) = true then locA dy e else locB dz e)

omit [DecidableEq G] in
theorem cutZ_symm (M : Mirror dy dz m) (e : Bond G) : (cutZ M e)ᵀ = cutZ M e :=
  mm_symm (fun _ => rfl) fun _ => rfl

theorem couplings_swap {x y : ℝ} (hxy : x = y) (z : ℝ) (c : Fin 3) :
    couplings x y z (swapXY c) = couplings x y z c := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [couplings, swapXY, hxy]

theorem rpA_symm (M : Mirror dy dz m) (x y z : ℝ) : (rpA M x y z)ᵀ = rpA M x y z := by
  unfold rpA
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rw [transpose_smul, transpose_neg, bondM_symm M e.2 h.1 h.2 (rpLoc_ne e)]
  · exact transpose_zero

variable [NeZero m]

theorem rpAR_eq (M : Mirror dy dz m) {x y : ℝ} (hxy : x = y) (z : ℝ) :
    rpAR M x y z = rpA M x y z := by
  unfold rpAR rpA
  rw [← Equiv.sum_comp M.muEquiv]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (if M.inL (locA dy (M.mu e)) = false ∧ M.inL (locB dz (M.mu e)) = false then
    couplings x y z (M.mu e).2 • -(bondM M (swapXY (M.mu e).2) (M.theta (locA dy (M.mu e)))
      (M.theta (locB dz (M.mu e))))ᵀ else 0) = _
  rw [M.mu_locA, M.mu_locB, M.mu_type, swapXY_swapXY, M.theta_theta, M.theta_theta,
    M.inL_theta, M.inL_theta, couplings_swap hxy]
  cases hA : M.inL (locA dy e) <;> cases hB : M.inL (locB dz e)
  · simp
  · simp
  · simp
  · simp only [Bool.not_true, and_self, if_true]
    rw [bondM_comm, bondM_symm M e.2 hA hB (rpLoc_ne e)]

omit [DecidableEq G] [Fintype G] in
/-- A bond that crosses the mirror is a z bond joining a site to its mirror image. -/
theorem cut_geom (M : Mirror dy dz m) (e : Bond G)
    (h : M.inL (locA dy e) ≠ M.inL (locB dz e)) :
    e.2 = 2 ∧ (M.inL (locA dy e) = true → locB dz e = M.theta (locA dy e)) ∧
      (M.inL (locB dz e) = true → locA dy e = M.theta (locB dz e)) := by
  obtain ⟨g, c⟩ := e
  rcases fin3_cases c with rfl | rfl | rfl
  · exact absurd (by simp [Mirror.inL, rpLocA, rpLocB]) h
  · exact absurd (by simp [Mirror.inL, rpLocA, rpLocB, M.row_dy]) h
  · refine ⟨rfl, fun hA => ?_, fun hB => ?_⟩
    · have hB : M.inL (locB dz (g, 2)) = false := by
        cases hb : M.inL (locB dz (g, 2))
        · rfl
        · exact absurd (hA.trans hb.symm) h
      have hr : M.row g = (m : ZMod (2 * m)) := by
        apply inLb_cut_hi
        · simpa [Mirror.inL, rpLocA] using hA
        · simpa [Mirror.inL, rpLocB, M.row_dz] using hB
      simp [rpLocA, rpLocB, Mirror.theta, M.fix g (Or.inr hr)]
    · have hA : M.inL (locA dy (g, 2)) = false := by
        cases ha : M.inL (locA dy (g, 2))
        · rfl
        · exact absurd (ha.trans hB.symm) h
      have hr : M.row g = 0 := by
        apply inLb_cut_lo
        · simpa [Mirror.inL, rpLocA] using hA
        · simpa [Mirror.inL, rpLocB, M.row_dz] using hB
      have h3 : M.nu (g + dz) + dz + dy = g := by
        rw [M.nu_dz, M.fix g (Or.inl hr)]
      simp [rpLocA, rpLocB, Mirror.theta, h3]

end Ham

/-! ### The map to spin states is real linear, and carries the Hamiltonian -/

section HamT

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {dy dz : G} {m : ℕ}

omit [DecidableEq G] in
theorem rpT_add (M : Mirror dy dz m) (ε : Bool) (Φ Ψ : Sq (LSite M → Bool)) :
    rpT M ε (Φ + Ψ) = rpT M ε Φ + rpT M ε Ψ := by
  funext s
  simp only [rpT_apply, Matrix.add_apply, Pi.add_apply]
  push_cast
  ring

omit [DecidableEq G] in
theorem rpT_zero (M : Mirror dy dz m) (ε : Bool) : rpT M ε (0 : Sq (LSite M → Bool)) = 0 := by
  funext s
  simp [rpT_apply]

omit [DecidableEq G] in
theorem rpT_neg (M : Mirror dy dz m) (ε : Bool) (Φ : Sq (LSite M → Bool)) :
    rpT M ε (-Φ) = -rpT M ε Φ := by
  funext s
  simp [rpT_apply]

omit [DecidableEq G] in
theorem rpT_sub (M : Mirror dy dz m) (ε : Bool) (Φ Ψ : Sq (LSite M → Bool)) :
    rpT M ε (Φ - Ψ) = rpT M ε Φ - rpT M ε Ψ := by
  rw [sub_eq_add_neg, rpT_add, rpT_neg, sub_eq_add_neg]

omit [DecidableEq G] in
theorem rpT_smul (M : Mirror dy dz m) (ε : Bool) (r : ℝ) (Φ : Sq (LSite M → Bool))
    (s : Site G → Bool) : rpT M ε (r • Φ) s = (r : ℂ) * rpT M ε Φ s := by
  simp only [rpT_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

omit [DecidableEq G] in
theorem rpT_sum (M : Mirror dy dz m) (ε : Bool) {κ : Type} (t : Finset κ)
    (X : κ → Sq (LSite M → Bool)) : rpT M ε (∑ j ∈ t, X j) = ∑ j ∈ t, rpT M ε (X j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [rpT_zero]
  | insert j t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, rpT_add, ih]

variable [NeZero m]

theorem bondTerm (M : Mirror dy dz m) (ε : Bool) (x y z : ℝ) (e : Bond G)
    (Φ : Sq (LSite M → Bool)) :
    (couplings x y z e.2 : ℂ) •
        -((sigma e.2 (locA dy e) * sigma e.2 (locB dz e)) (rpT M ε Φ)) =
      rpT M ε
        ((if M.inL (locA dy e) = true ∧ M.inL (locB dz e) = true then
            couplings x y z e.2 • -(bondM M e.2 (locA dy e) (locB dz e)) else 0) * Φ +
          Φ * (if M.inL (locA dy e) = false ∧ M.inL (locB dz e) = false then
            couplings x y z e.2 •
              -(bondM M (swapXY e.2) (M.theta (locA dy e)) (M.theta (locB dz e)))ᵀ else 0) -
          cutC M ε x y z e • (cutZ M e * Φ * (cutZ M e)ᵀ)) := by
  funext s
  rw [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  cases hA : M.inL (locA dy e) <;> cases hB : M.inL (locB dz e)
  · rw [bond_RR M ε e.2 hA hB (rpLoc_ne e)]
    simp only [cutC, hA, hB, if_true, Bool.false_eq_true, and_self, if_false, zero_smul,
      Matrix.zero_mul, zero_add, sub_zero, Matrix.mul_smul, Matrix.mul_neg, rpT_smul, rpT_neg,
      Pi.neg_apply]
  · have hne : M.inL (locA dy e) ≠ M.inL (locB dz e) := by rw [hA, hB]; simp
    obtain ⟨h2, -, hT⟩ := cut_geom M e hne
    rw [hT hB, h2, bond_cut' M ε hB]
    simp only [cutC, cutZ, hA, hB, h2, and_false, false_and,
      if_false, Matrix.zero_mul, Matrix.mul_zero, zero_add, zero_sub, rpT_smul, rpT_neg,
      Pi.neg_apply, Bool.false_eq, Bool.true_eq_false, couplings]
    simp
    ring
  · have hne : M.inL (locA dy e) ≠ M.inL (locB dz e) := by rw [hA, hB]; simp
    obtain ⟨h2, hT, -⟩ := cut_geom M e hne
    rw [hT hA, h2, bond_cut M ε hA]
    simp only [cutC, cutZ, hA, hB, h2, if_true, Bool.false_eq_true, and_false, false_and,
      if_false, Matrix.zero_mul, Matrix.mul_zero, zero_add, zero_sub, rpT_smul, rpT_neg,
      Pi.neg_apply, Bool.true_eq, Bool.false_eq_true, couplings]
    simp
    ring
  · rw [bond_LL M ε e.2 hA hB (rpLoc_ne e)]
    simp only [cutC, hA, hB, if_true, Bool.true_eq_false, and_self, if_false, zero_smul,
      Matrix.mul_zero, add_zero, sub_zero, Matrix.smul_mul, Matrix.neg_mul, rpT_smul, rpT_neg,
      Pi.neg_apply]

/-- Kitaev's Hamiltonian acts on the matrix picture as the reflection-symmetric form. -/
theorem rpT_spinH (M : Mirror dy dz m) (ε : Bool) {x y : ℝ} (hxy : x = y) (z : ℝ)
    (Φ : Sq (LSite M → Bool)) :
    spinH dy dz x y z (rpT M ε Φ) =
      rpT M ε (rpH (rpA M x y z) (cutC M ε x y z) (cutZ M) Φ) := by
  rw [spinH_apply, rpH]
  nth_rewrite 2 [← rpAR_eq M hxy z]
  unfold rpA rpAR
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, rpT_sum]
  exact Finset.sum_congr rfl fun e _ => bondTerm M ε x y z e Φ

end HamT

end PartD5

section PartD6

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Reflected ground states of the spin Hamiltonian

For equal x and y couplings on a mirror torus the spin Hamiltonian has a least eigenvalue, attained
on a vector with real entries, and reflecting a ground state through the mirror (the matrix
`√(Φ Φᵀ)` or `√(Φᵀ Φ)` in the matrix picture) gives a ground state again. -/

section Readings

variable {ι : Type}

/-- A vector of the spin space all of whose entries are real. -/
def isReal (f : Fock ι) : Prop := ∀ s, (f s).im = 0

/-- The eigenvector relation read entry by entry. -/
theorem eig_fock {U : Op (Fock ι)} {r : ℝ} {v : Fock ι} :
    eig U r v ↔ ∀ t, U v t = (r : ℂ) * v t := by
  constructor
  · intro h t
    rw [show U v = _ from h]
    rfl
  · intro h
    unfold eig
    funext t
    rw [h t]
    rfl

/-- Real and imaginary parts of a relation between real numbers read in the complex numbers. -/
theorem ofReal_split {a b c d E : ℝ}
    (h : (a : ℂ) + Complex.I * (b : ℂ) = (E : ℂ) * ((c : ℂ) + Complex.I * (d : ℂ))) :
    a = E * c ∧ b = E * d := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- A sign that makes the weight of the bonds cut by the mirror nonnegative. -/
theorem cutSign (z : ℝ) : ∃ ε : Bool, 0 ≤ phase ε * z := by
  rcases le_total 0 z with h | h
  · refine ⟨false, ?_⟩
    rw [show phase false = 1 from rfl, one_mul]
    exact h
  · refine ⟨true, ?_⟩
    rw [show phase true = -1 from rfl, neg_one_mul]
    exact neg_nonneg.mpr h

end Readings

section SpinGround

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {dy dz : G} {m : ℕ} [NeZero m]

omit [DecidableEq G] [NeZero m] in
theorem rpT_isReal (M : Mirror dy dz m) (ε : Bool) (Φ : Sq (LSite M → Bool)) :
    isReal (rpT M ε Φ) := fun _ => Complex.ofReal_im _

omit [DecidableEq G] in
theorem rpT_ne_zero {M : Mirror dy dz m} {ε : Bool} {Φ : Sq (LSite M → Bool)} (h : Φ ≠ 0) :
    rpT M ε Φ ≠ 0 :=
  fun h0 => h (rpT_inj M ε (h0.trans (rpT_zero M ε).symm))

omit [DecidableEq G] in
/-- An eigenvector relation on a state of the matrix picture, read on the matrix. -/
theorem eig_rpT {M : Mirror dy dz m} {ε : Bool} {O : Op (Fock (Site G))}
    {Φ Ψ : Sq (LSite M → Bool)} (h : O (rpT M ε Φ) = rpT M ε Ψ) (r : ℝ) :
    eig O r (rpT M ε Φ) ↔ Ψ = r • Φ := by
  rw [eig_fock, h]
  constructor
  · intro h1
    apply rpT_inj M ε
    funext t
    rw [h1 t, rpT_smul]
  · intro h1 t
    rw [h1, rpT_smul]

omit [DecidableEq G] [Fintype G] in
theorem cutC_nonneg (M : Mirror dy dz m) {ε : Bool} {z : ℝ} (hε : 0 ≤ phase ε * z) (x y : ℝ)
    (e : Bond G) : 0 ≤ cutC M ε x y z e := by
  unfold cutC
  split_ifs with h
  · exact le_rfl
  · have hc : couplings x y z 2 = z := by simp [couplings]
    rw [(cut_geom M e h).1, hc]
    exact hε

/-- **Reflected ground states.** For equal x and y couplings on a mirror torus (`ε` a sign with
`phase ε * z ≥ 0`): the spin Hamiltonian has a least real eigenvalue `e`; it is attained on a state
of the matrix picture (a vector with real entries); and if the state of a real matrix `Φ` is a
ground state, so are the states of the reflected matrices `√(Φ Φᵀ)` and `√(Φᵀ Φ)`. -/
theorem rpSpinGround (M : Mirror dy dz m) {x y : ℝ} (hxy : x = y) {z : ℝ} {ε : Bool}
    (hε : 0 ≤ phase ε * z) :
    ∃ e : ℝ, (∃ Φ : Sq (LSite M → Bool), Φ ≠ 0 ∧ eig (spinH dy dz x y z) e (rpT M ε Φ)) ∧
      (∀ (E : ℝ) (f : Fock (Site G)), f ≠ 0 → eig (spinH dy dz x y z) E f → e ≤ E) ∧
      ∀ Φ : Sq (LSite M → Bool), eig (spinH dy dz x y z) e (rpT M ε Φ) →
        eig (spinH dy dz x y z) e (rpT M ε (leftRoot Φ)) ∧
          eig (spinH dy dz x y z) e (rpT M ε (leftRoot Φᵀ)) := by
  obtain ⟨e, ⟨Φ0, h0, hΦ0⟩, hmin, hrefl⟩ :=
    rpGround (rpA_symm M x y z) (cutC_nonneg M hε x y) (cutZ_symm M)
  have key : ∀ (Φ : Sq (LSite M → Bool)) (r : ℝ), eig (spinH dy dz x y z) r (rpT M ε Φ) ↔
      rpH (rpA M x y z) (cutC M ε x y z) (cutZ M) Φ = r • Φ :=
    fun Φ r => eig_rpT (rpT_spinH M ε hxy z Φ) r
  refine ⟨e, ⟨Φ0, h0, (key Φ0 e).mpr hΦ0⟩, ?_, fun Φ hΦ => ?_⟩
  · intro E f hf hE
    have hE' := eig_fock.mp hE
    obtain ⟨Φ1, h1⟩ := rpT_surj M ε (fun s => ((f s).re : ℂ)) (fun _ => Complex.ofReal_im _)
    obtain ⟨Φ2, h2⟩ := rpT_surj M ε (fun s => ((f s).im : ℂ)) (fun _ => Complex.ofReal_im _)
    have hf' : f = rpT M ε Φ1 + Complex.I • rpT M ε Φ2 := by
      funext s
      rw [h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Complex.re_add_im]
    have hsplit : ∀ s,
        rpT M ε (rpH (rpA M x y z) (cutC M ε x y z) (cutZ M) Φ1) s = (E : ℂ) * rpT M ε Φ1 s ∧
        rpT M ε (rpH (rpA M x y z) (cutC M ε x y z) (cutZ M) Φ2) s = (E : ℂ) * rpT M ε Φ2 s := by
      intro s
      have hs := hE' s
      rw [hf', map_add, map_smul, rpT_spinH M ε hxy z, rpT_spinH M ε hxy z] at hs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rpT_apply] at hs
      obtain ⟨p, q⟩ := ofReal_split hs
      refine ⟨?_, ?_⟩
      · rw [rpT_apply, rpT_apply, p, Complex.ofReal_mul]
      · rw [rpT_apply, rpT_apply, q, Complex.ofReal_mul]
    have e1 : rpH (rpA M x y z) (cutC M ε x y z) (cutZ M) Φ1 = E • Φ1 := by
      apply rpT_inj M ε
      funext s
      rw [(hsplit s).1, rpT_smul]
    have e2 : rpH (rpA M x y z) (cutC M ε x y z) (cutZ M) Φ2 = E • Φ2 := by
      apply rpT_inj M ε
      funext s
      rw [(hsplit s).2, rpT_smul]
    by_cases hz1 : Φ1 = 0
    · have hz2 : Φ2 ≠ 0 := by
        intro hz2
        apply hf
        rw [hf', hz1, hz2, rpT_zero, smul_zero, add_zero]
      exact hmin Φ2 E hz2 e2
    · exact hmin Φ1 E hz1 e1
  · obtain ⟨r1, r2⟩ := hrefl Φ ((key Φ e).mp hΦ)
    exact ⟨(key _ e).mpr r1, (key _ e).mpr r2⟩

/-- The least eigenvalue of the spin Hamiltonian is attained on a vector with real entries. -/
theorem spinGround (M : Mirror dy dz m) {x y : ℝ} (hxy : x = y) (z : ℝ) :
    ∃ (e : ℝ) (f : Fock (Site G)), f ≠ 0 ∧ isReal f ∧ eig (spinH dy dz x y z) e f ∧
      ∀ (E : ℝ) (f' : Fock (Site G)), f' ≠ 0 → eig (spinH dy dz x y z) E f' → e ≤ E := by
  obtain ⟨ε, hε⟩ := cutSign z
  obtain ⟨e, ⟨Φ0, h0, hΦ0⟩, hmin, -⟩ := rpSpinGround M hxy hε
  exact ⟨e, rpT M ε Φ0, rpT_ne_zero h0, rpT_isReal M ε Φ0, hΦ0, hmin⟩

end SpinGround

/-! ## The smallest mirror torus -/

section Smallest

/-- The row of a cell of the ring of four cells: its residue modulo two. -/
def rowZ4 : ZMod 4 → ZMod (2 * 1) := ZMod.castHom (show 2 * 1 ∣ 4 by norm_num) (ZMod (2 * 1))

theorem mirrorZ4_isMirror : IsMirror (2 : ZMod 4) (1 : ZMod 4) 1 id rowZ4 where
  nu_nu _ := rfl
  nu_dy _ := rfl
  nu_dz g := by
    have h : (1 : ZMod 4) + (1 + 2) = 0 := rfl
    change g + 1 + 1 + 2 = g
    rw [add_assoc, add_assoc, h, add_zero]
  row_dy g := by
    have h : rowZ4 2 = 0 := rfl
    unfold rowZ4 at h ⊢
    rw [map_add, h, add_zero]
  row_dz g := by
    unfold rowZ4
    rw [map_add, map_one]
  row_nu g := (ZMod.neg_eq_self_mod_two (rowZ4 g)).symm
  fix _ _ := rfl

/-- The smallest mirror torus: four cells in a ring with `dy = 2` and `dz = 1`, two rows of two
cells each; the reflection fixes every cell and exchanges the two sublattices. -/
def mirrorZ4 : Mirror (2 : ZMod 4) (1 : ZMod 4) 1 := ⟨(id, rowZ4), mirrorZ4_isMirror⟩

theorem two_ne_zero_Z4 : (2 : ZMod 4) ≠ 0 := by
  intro h
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_two_eq_two_mod, ZMod.val_zero] at h1
  norm_num at h1

end Smallest

end PartD6

section PartD7

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Two more orderings of the six bond terms of a hexagon -/

section Orderings

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Two products of two factors anticommute when the second factors anticommute and every other
pair of factors commutes. -/
theorem bondAnti {A1 A2 B1 B2 : Op V} (h11 : Commute A1 B1) (h12 : Commute A1 B2)
    (h21 : Commute A2 B1) (h22 : anti A2 B2) :
    A1 * A2 * (B1 * B2) = -(B1 * B2 * (A1 * A2)) := by
  have e22 : A2 * B2 = -(B2 * A2) := h22
  calc A1 * A2 * (B1 * B2) = A1 * (A2 * B1) * B2 := by simp only [mul_assoc]
    _ = A1 * (B1 * A2) * B2 := by rw [h21.eq]
    _ = A1 * B1 * (A2 * B2) := by simp only [mul_assoc]
    _ = B1 * A1 * -(B2 * A2) := by rw [h11.eq, e22]
    _ = -(B1 * (A1 * B2) * A2) := by simp only [mul_neg, mul_assoc]
    _ = -(B1 * (B2 * A1) * A2) := by rw [h12.eq]
    _ = -(B1 * B2 * (A1 * A2)) := by simp only [mul_assoc]

/-- Exchanging two neighbouring pairs that anticommute leaves a product of six unchanged. -/
theorem sixSwap {K1 K2 K3 K4 K5 K6 : Op V} (h23 : K2 * K3 = -(K3 * K2))
    (h45 : K4 * K5 = -(K5 * K4)) :
    K1 * (K2 * (K3 * (K4 * (K5 * (K6 * 1))))) = K1 * (K3 * (K2 * (K5 * (K4 * (K6 * 1))))) := by
  have a : K2 * (K3 * (K4 * (K5 * (K6 * 1)))) = K2 * K3 * (K4 * K5 * K6) := by
    simp only [mul_assoc, mul_one]
  have b : K3 * (K2 * (K5 * (K4 * (K6 * 1)))) = K3 * K2 * (K5 * K4 * K6) := by
    simp only [mul_assoc, mul_one]
  rw [a, b, h23, h45]
  simp only [neg_mul, mul_neg, neg_neg]

/-- Exchanging two pairs that commute. -/
theorem sixSwap' {K1 K2 K3 K4 K5 K6 : Op V} (h13 : K1 * K3 = K3 * K1)
    (h46 : K4 * K6 = K6 * K4) :
    K1 * (K3 * (K2 * (K5 * (K4 * (K6 * 1))))) = K3 * (K1 * (K2 * (K5 * (K6 * (K4 * 1))))) := by
  have a : K1 * (K3 * (K2 * (K5 * (K4 * (K6 * 1))))) = K1 * K3 * (K2 * (K5 * (K4 * K6))) := by
    simp only [mul_assoc, mul_one]
  have b : K3 * (K1 * (K2 * (K5 * (K6 * (K4 * 1))))) = K3 * K1 * (K2 * (K5 * (K6 * K4))) := by
    simp only [mul_assoc, mul_one]
  rw [a, b, h13, h46]

end Orderings

section HexOrder

variable {G : Type} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
theorem siteA_ne {a b : G} (h : a ≠ b) : ((false, a) : Site G) ≠ (false, b) :=
  fun e => h (congrArg Prod.snd e)

omit [AddCommGroup G] [DecidableEq G] in
theorem siteB_ne {a b : G} (h : a ≠ b) : ((true, a) : Site G) ≠ (true, b) :=
  fun e => h (congrArg Prod.snd e)

omit [AddCommGroup G] [DecidableEq G] in
theorem siteAB_ne (a b : G) : ((false, a) : Site G) ≠ (true, b) :=
  fun e => Bool.noConfusion (congrArg Prod.fst e)

omit [AddCommGroup G] [DecidableEq G] in
theorem siteBA_ne (a b : G) : ((true, a) : Site G) ≠ (false, b) :=
  fun e => Bool.noConfusion (congrArg Prod.fst e)

/-- The bond term of a bond: the two Pauli operators of its type at its two ends. -/
def bondOp (dy dz : G) (e : Bond G) : Op (Fock (Site G)) :=
  sigma e.2 (locA dy e) * sigma e.2 (locB dz e)

theorem bondOp_x (dy dz g : G) :
    bondOp dy dz (g, 0) = sigma 0 (false, g) * sigma 0 (true, g) := rfl

theorem bondOp_y (dy dz g : G) :
    bondOp dy dz (g, 1) = sigma 1 (false, g + dy) * sigma 1 (true, g) := rfl

theorem bondOp_z (dy dz g : G) :
    bondOp dy dz (g, 2) = sigma 2 (false, g) * sigma 2 (true, g + dz) := rfl

theorem hexAnti23 (dy dz g : G) (hz : dz ≠ 0) :
    bondOp dy dz (g + dy, 2) * bondOp dy dz (g + dy + dz, 0) =
      -(bondOp dy dz (g + dy + dz, 0) * bondOp dy dz (g + dy, 2)) := by
  rw [bondOp_z, bondOp_x]
  exact bondAnti (sigma_comm_of_ne (siteA_ne fun h => hz (left_eq_add.mp h)) 2 0)
    (sigma_comm_of_ne (siteAB_ne _ _) 2 0) (sigma_comm_of_ne (siteBA_ne _ _) 2 0)
    (sigma_anti_of_ne (by simp) _)

theorem hexAnti45 (dy dz g : G) (hyz : dy + dz ≠ 0) :
    bondOp dy dz (g + dz, 1) * bondOp dy dz (g, 2) =
      -(bondOp dy dz (g, 2) * bondOp dy dz (g + dz, 1)) := by
  rw [bondOp_y, bondOp_z]
  have hne : g + dz + dy ≠ g := fun h => hyz (by
    rw [add_assoc] at h
    rw [add_comm]
    exact add_eq_left.mp h)
  exact bondAnti (sigma_comm_of_ne (siteA_ne hne) 1 2) (sigma_comm_of_ne (siteAB_ne _ _) 1 2)
    (sigma_comm_of_ne (siteBA_ne _ _) 1 2) (sigma_anti_of_ne (by simp) _)

theorem hexComm13 (dy dz g : G) (hz : dz ≠ 0) (hyz : dy + dz ≠ 0) :
    bondOp dy dz (g, 1) * bondOp dy dz (g + dy + dz, 0) =
      bondOp dy dz (g + dy + dz, 0) * bondOp dy dz (g, 1) := by
  rw [bondOp_y, bondOp_x]
  have hne : g ≠ g + dy + dz := fun h => hyz (by
    rw [add_assoc] at h
    exact left_eq_add.mp h)
  exact (((sigma_comm_of_ne (siteA_ne fun h => hz (left_eq_add.mp h)) 1 0).mul_right
    (sigma_comm_of_ne (siteAB_ne _ _) 1 0)).mul_left
    ((sigma_comm_of_ne (siteBA_ne _ _) 1 0).mul_right (sigma_comm_of_ne (siteB_ne hne) 1 0))).eq

theorem hexComm46 (dy dz g : G) (hz : dz ≠ 0) (hyz : dy + dz ≠ 0) :
    bondOp dy dz (g + dz, 1) * bondOp dy dz (g, 0) =
      bondOp dy dz (g, 0) * bondOp dy dz (g + dz, 1) := by
  rw [bondOp_y, bondOp_x]
  have hne : g + dz + dy ≠ g := fun h => hyz (by
    rw [add_assoc] at h
    rw [add_comm]
    exact add_eq_left.mp h)
  exact (((sigma_comm_of_ne (siteA_ne hne) 1 0).mul_right
    (sigma_comm_of_ne (siteAB_ne _ _) 1 0)).mul_left
    ((sigma_comm_of_ne (siteBA_ne _ _) 1 0).mul_right
      (sigma_comm_of_ne (siteB_ne fun h => hz (add_eq_left.mp h)) 1 0))).eq

/-- The six bonds of a hexagon in the order used for the left half and for the mirror. -/
def hexL (dy dz g : G) : List (Bond G) :=
  [(g, 1), (g + dy + dz, 0), (g + dy, 2), (g, 2), (g + dz, 1), (g, 0)]

/-- The six bonds of a hexagon in the order whose mirror image is `hexL` of the mirror cell. -/
def hexR (dy dz g : G) : List (Bond G) :=
  [(g + dy + dz, 0), (g, 1), (g + dy, 2), (g, 2), (g, 0), (g + dz, 1)]

theorem plaquette_hexL (dy dz g : G) (hz : dz ≠ 0) (hyz : dy + dz ≠ 0) :
    plaquette dy dz g = ((hexL dy dz g).map (bondOp dy dz)).prod := by
  have h : plaquette dy dz g = ((hexagon dy dz g).map (bondOp dy dz)).prod :=
    plaquette_eq_bonds dy dz g hyz
  rw [h]
  simp only [hexagon, hexL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  exact sixSwap (hexAnti23 dy dz g hz) (hexAnti45 dy dz g hyz)

theorem plaquette_hexR (dy dz g : G) (hz : dz ≠ 0) (hyz : dy + dz ≠ 0) :
    plaquette dy dz g = ((hexR dy dz g).map (bondOp dy dz)).prod := by
  rw [plaquette_hexL dy dz g hz hyz]
  simp only [hexL, hexR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  exact sixSwap' (hexComm13 dy dz g hz hyz) (hexComm46 dy dz g hz hyz)

end HexOrder

/-! ## Words of bond terms in the matrix picture -/

section WordM

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {dy dz : G} {m : ℕ}

/-- The left factor of a bond term in the matrix picture. -/
def bL (M : Mirror dy dz m) (e : Bond G) : Sq (LSite M → Bool) :=
  if M.inL (locA dy e) = true ∧ M.inL (locB dz e) = true then
    bondM M e.2 (locA dy e) (locB dz e)
  else if M.inL (locA dy e) = M.inL (locB dz e) then 1 else cutZ M e

/-- The right factor of a bond term in the matrix picture. -/
def bR (M : Mirror dy dz m) (e : Bond G) : Sq (LSite M → Bool) :=
  if M.inL (locA dy e) = false ∧ M.inL (locB dz e) = false then
    bondM M (swapXY e.2) (M.theta (locA dy e)) (M.theta (locB dz e))
  else if M.inL (locA dy e) = M.inL (locB dz e) then 1 else cutZ M e

/-- The sign of a bond term in the matrix picture. -/
def bS (M : Mirror dy dz m) (ε : Bool) (e : Bond G) : ℝ :=
  if M.inL (locA dy e) = M.inL (locB dz e) then 1 else phase ε

theorem bL_in (M : Mirror dy dz m) {e : Bond G} (hA : M.inL (locA dy e) = true)
    (hB : M.inL (locB dz e) = true) : bL M e = bondM M e.2 (locA dy e) (locB dz e) := by
  unfold bL
  rw [if_pos ⟨hA, hB⟩]

theorem bR_in (M : Mirror dy dz m) {e : Bond G} (hA : M.inL (locA dy e) = true)
    (hB : M.inL (locB dz e) = true) : bR M e = 1 := by
  unfold bR
  rw [if_neg (fun hc => Bool.noConfusion (hA.symm.trans hc.1)), if_pos (hA.trans hB.symm)]

theorem bL_out (M : Mirror dy dz m) {e : Bond G} (hA : M.inL (locA dy e) = false)
    (hB : M.inL (locB dz e) = false) : bL M e = 1 := by
  unfold bL
  rw [if_neg (fun hc => Bool.noConfusion (hA.symm.trans hc.1)), if_pos (hA.trans hB.symm)]

theorem bR_out (M : Mirror dy dz m) {e : Bond G} (hA : M.inL (locA dy e) = false)
    (hB : M.inL (locB dz e) = false) :
    bR M e = bondM M (swapXY e.2) (M.theta (locA dy e)) (M.theta (locB dz e)) := by
  unfold bR
  rw [if_pos ⟨hA, hB⟩]

theorem bL_cut (M : Mirror dy dz m) {e : Bond G}
    (h : M.inL (locA dy e) ≠ M.inL (locB dz e)) : bL M e = cutZ M e := by
  unfold bL
  rw [if_neg (fun hc => h (hc.1.trans hc.2.symm)), if_neg h]

theorem bR_cut (M : Mirror dy dz m) {e : Bond G}
    (h : M.inL (locA dy e) ≠ M.inL (locB dz e)) : bR M e = cutZ M e := by
  unfold bR
  rw [if_neg (fun hc => h (hc.1.trans hc.2.symm)), if_neg h]

omit [DecidableEq G] [Fintype G] in
theorem bS_eq (M : Mirror dy dz m) (ε : Bool) {e : Bond G}
    (h : M.inL (locA dy e) = M.inL (locB dz e)) : bS M ε e = 1 := by
  unfold bS
  rw [if_pos h]

omit [DecidableEq G] [Fintype G] in
theorem bS_cut (M : Mirror dy dz m) (ε : Bool) {e : Bond G}
    (h : M.inL (locA dy e) ≠ M.inL (locB dz e)) : bS M ε e = phase ε := by
  unfold bS
  rw [if_neg h]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.inL_locA (M : Mirror dy dz m) (g : G) (c : Fin 3) :
    M.inL (locA dy (g, c)) = inLb m (M.row g) := by
  rw [rpLocA]
  change inLb m (M.row (if c = 1 then g + dy else g)) = inLb m (M.row g)
  split_ifs
  · rw [M.row_dy]
  · rfl

omit [DecidableEq G] [Fintype G] in
theorem Mirror.inL_locB (M : Mirror dy dz m) (g : G) (c : Fin 3) :
    M.inL (locB dz (g, c)) = inLb m (if c = 2 then M.row g + 1 else M.row g) := by
  rw [rpLocB]
  change inLb m (M.row (if c = 2 then g + dz else g)) =
    inLb m (if c = 2 then M.row g + 1 else M.row g)
  split_ifs
  · rw [M.row_dz]
  · rfl

/-- The lower row of the hexagon of a cell lies in the left half. -/
def Mirror.lo (M : Mirror dy dz m) (g : G) : Bool := inLb m (M.row g)

/-- The upper row of the hexagon of a cell lies in the left half. -/
def Mirror.hi (M : Mirror dy dz m) (g : G) : Bool := inLb m (M.row g + 1)

omit [DecidableEq G] [Fintype G] in
/-- On which side of the mirror the two ends of the six bonds of a hexagon lie. -/
theorem Mirror.hexSides (M : Mirror dy dz m) (g : G) :
    (M.inL (locA dy (g, 1)) = M.lo g ∧ M.inL (locB dz (g, 1)) = M.lo g) ∧
    (M.inL (locA dy (g + dy + dz, 0)) = M.hi g ∧ M.inL (locB dz (g + dy + dz, 0)) = M.hi g) ∧
    (M.inL (locA dy (g + dy, 2)) = M.lo g ∧ M.inL (locB dz (g + dy, 2)) = M.hi g) ∧
    (M.inL (locA dy (g, 2)) = M.lo g ∧ M.inL (locB dz (g, 2)) = M.hi g) ∧
    (M.inL (locA dy (g + dz, 1)) = M.hi g ∧ M.inL (locB dz (g + dz, 1)) = M.hi g) ∧
    (M.inL (locA dy (g, 0)) = M.lo g ∧ M.inL (locB dz (g, 0)) = M.lo g) := by
  simp [Mirror.lo, Mirror.hi, Mirror.inL_locA, Mirror.inL_locB, M.row_dy, M.row_dz]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.nu_dyz (M : Mirror dy dz m) (g : G) : M.nu (g + dy + dz) + dz = M.nu g := by
  have h := M.nu_dz (g + dy)
  rw [M.nu_dy] at h
  exact add_right_cancel h

omit [DecidableEq G] [Fintype G] in
theorem Mirror.nu_dzy (M : Mirror dy dz m) (g : G) : M.nu (g + dz) + dy + dz = M.nu g := by
  rw [add_right_comm, M.nu_dz]

omit [DecidableEq G] [Fintype G] in
/-- The mirror image of the bonds of a hexagon, in the order `hexR`, is the list `hexL` of the
mirror cell. -/
theorem Mirror.hexR_mu (M : Mirror dy dz m) (g : G) :
    (hexR dy dz g).map M.mu = hexL dy dz (M.nu g) := by
  simp only [hexR, hexL, List.map_cons, List.map_nil, M.mu_x, M.mu_y, M.mu_z, M.nu_dy, M.nu_dyz,
    M.nu_dzy]

variable [NeZero m]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.lo_nu (M : Mirror dy dz m) (g : G) : M.lo (M.nu g) = !M.hi g := by
  have h : -M.row g = 1 - (M.row g + 1) := by ring
  unfold Mirror.lo Mirror.hi
  rw [M.row_nu, h, inLb_one_sub]

omit [DecidableEq G] [Fintype G] in
theorem Mirror.hi_nu (M : Mirror dy dz m) (g : G) : M.hi (M.nu g) = !M.lo g := by
  unfold Mirror.lo Mirror.hi
  rw [M.row_nu, neg_add_eq_sub, inLb_one_sub]

/-- A bond of the mirror half reads on the right as its mirror image reads on the left. -/
theorem bR_eq_bL_mu (M : Mirror dy dz m) {e : Bond G} (hA : M.inL (locA dy e) = false)
    (hB : M.inL (locB dz e) = false) : bR M e = bL M (M.mu e) := by
  have hA' : M.inL (locA dy (M.mu e)) = true := by
    rw [M.mu_locA, M.inL_theta, hB]
    rfl
  have hB' : M.inL (locB dz (M.mu e)) = true := by
    rw [M.mu_locB, M.inL_theta, hA]
    rfl
  rw [bR_out M hA hB, bL_in M hA' hB', M.mu_type, M.mu_locA, M.mu_locB, bondM_comm]

/-- **A bond term in the matrix picture**: a sign, a matrix on the left and a matrix on the right. -/
theorem bondAct (M : Mirror dy dz m) (ε : Bool) (e : Bond G) (Φ : Sq (LSite M → Bool)) :
    bondOp dy dz e (rpT M ε Φ) = rpT M ε (bS M ε e • (bL M e * Φ * (bR M e)ᵀ)) := by
  cases hA : M.inL (locA dy e) <;> cases hB : M.inL (locB dz e)
  · rw [bS_eq M ε (hA.trans hB.symm), bL_out M hA hB, bR_out M hA hB, one_smul, Matrix.one_mul]
    exact bond_RR M ε e.2 hA hB (rpLoc_ne e) Φ
  · have hne : M.inL (locA dy e) ≠ M.inL (locB dz e) := by rw [hA, hB]; simp
    obtain ⟨h2, -, hT⟩ := cut_geom M e hne
    have hc : cutZ M e = zM M (locB dz e) := by simp [cutZ, hA]
    rw [bS_cut M ε hne, bL_cut M hne, bR_cut M hne, hc, ← bond_cut' M ε hB Φ]
    unfold bondOp
    rw [hT hB, h2]
  · have hne : M.inL (locA dy e) ≠ M.inL (locB dz e) := by rw [hA, hB]; simp
    obtain ⟨h2, hT, -⟩ := cut_geom M e hne
    have hc : cutZ M e = zM M (locA dy e) := by simp [cutZ, hA]
    rw [bS_cut M ε hne, bL_cut M hne, bR_cut M hne, hc, ← bond_cut M ε hA Φ]
    unfold bondOp
    rw [hT hA, h2]
  · rw [bS_eq M ε (hA.trans hB.symm), bL_in M hA hB, bR_in M hA hB, one_smul, transpose_one,
      Matrix.mul_one]
    exact bond_LL M ε e.2 hA hB (rpLoc_ne e) Φ

/-- **A word of bond terms in the matrix picture.** -/
theorem wordAct (M : Mirror dy dz m) (ε : Bool) (l : List (Bond G)) (Φ : Sq (LSite M → Bool)) :
    (l.map (bondOp dy dz)).prod (rpT M ε Φ) =
      rpT M ε ((l.map (bS M ε)).prod • ((l.map (bL M)).prod * Φ * ((l.map (bR M)).prod)ᵀ)) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Module.End.mul_apply, ih, bondAct]
    refine congrArg (rpT M ε) ?_
    rw [transpose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

/-- The matrix of the plaquette of a cell in the matrix picture. -/
def plaqM (M : Mirror dy dz m) (g : G) : Sq (LSite M → Bool) := ((hexL dy dz g).map (bL M)).prod

omit [DecidableEq G] [Fintype G] [NeZero m] in
theorem wordS_one (M : Mirror dy dz m) (ε : Bool) {l : List (Bond G)}
    (h : ∀ e ∈ l, M.inL (locA dy e) = M.inL (locB dz e)) : (l.map (bS M ε)).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact bS_eq M ε (h e he)

omit [NeZero m] in
theorem wordR_one (M : Mirror dy dz m) {l : List (Bond G)}
    (h : ∀ e ∈ l, M.inL (locA dy e) = true ∧ M.inL (locB dz e) = true) :
    (l.map (bR M)).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact bR_in M (h e he).1 (h e he).2

omit [NeZero m] in
theorem wordL_one (M : Mirror dy dz m) {l : List (Bond G)}
    (h : ∀ e ∈ l, M.inL (locA dy e) = false ∧ M.inL (locB dz e) = false) :
    (l.map (bL M)).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact bL_out M (h e he).1 (h e he).2

theorem wordR_mu (M : Mirror dy dz m) {l : List (Bond G)}
    (h : ∀ e ∈ l, M.inL (locA dy e) = false ∧ M.inL (locB dz e) = false) :
    (l.map (bR M)).prod = ((l.map M.mu).map (bL M)).prod := by
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun e he => bR_eq_bL_mu M (h e he).1 (h e he).2)

omit [DecidableEq G] [Fintype G] [NeZero m] in
theorem Mirror.hexL_sides (M : Mirror dy dz m) (g : G) :
    ∀ e ∈ hexL dy dz g, (M.inL (locA dy e) = M.lo g ∨ M.inL (locA dy e) = M.hi g) ∧
      (M.inL (locB dz e) = M.lo g ∨ M.inL (locB dz e) = M.hi g) := by
  intro e he
  simp only [hexL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Mirror.lo, Mirror.hi, Mirror.inL_locA, Mirror.inL_locB, M.row_dy, M.row_dz]

omit [DecidableEq G] [Fintype G] [NeZero m] in
theorem Mirror.hexR_sides (M : Mirror dy dz m) (g : G) :
    ∀ e ∈ hexR dy dz g, (M.inL (locA dy e) = M.lo g ∨ M.inL (locA dy e) = M.hi g) ∧
      (M.inL (locB dz e) = M.lo g ∨ M.inL (locB dz e) = M.hi g) := by
  intro e he
  simp only [hexR, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Mirror.lo, Mirror.hi, Mirror.inL_locA, Mirror.inL_locB, M.row_dy, M.row_dz]

/-- **A plaquette inside the left half** acts by a matrix on the left. -/
theorem plaq_left (M : Mirror dy dz m) (ε : Bool) {g : G} (h1 : M.lo g = true)
    (h2 : M.hi g = true) (Φ : Sq (LSite M → Bool)) :
    plaquette dy dz g (rpT M ε Φ) = rpT M ε (plaqM M g * Φ) := by
  have hin : ∀ e ∈ hexL dy dz g, M.inL (locA dy e) = true ∧ M.inL (locB dz e) = true := by
    intro e he
    obtain ⟨a, b⟩ := M.hexL_sides g e he
    rw [h1, h2] at a b
    exact ⟨a.elim id id, b.elim id id⟩
  rw [plaquette_hexL dy dz g M.dz_ne M.dyz_ne, wordAct,
    wordS_one M ε (fun e he => (hin e he).1.trans (hin e he).2.symm), wordR_one M hin, one_smul,
    transpose_one, Matrix.mul_one]
  rfl

/-- **A plaquette inside the mirror half** acts on the right by the transposed matrix of its
mirror image. -/
theorem plaq_right (M : Mirror dy dz m) (ε : Bool) {g : G} (h1 : M.lo g = false)
    (h2 : M.hi g = false) (Φ : Sq (LSite M → Bool)) :
    plaquette dy dz g (rpT M ε Φ) = rpT M ε (Φ * (plaqM M (M.nu g))ᵀ) := by
  have hout : ∀ e ∈ hexR dy dz g, M.inL (locA dy e) = false ∧ M.inL (locB dz e) = false := by
    intro e he
    obtain ⟨a, b⟩ := M.hexR_sides g e he
    rw [h1, h2] at a b
    exact ⟨a.elim id id, b.elim id id⟩
  rw [plaquette_hexR dy dz g M.dz_ne M.dyz_ne, wordAct,
    wordS_one M ε (fun e he => (hout e he).1.trans (hout e he).2.symm), wordL_one M hout,
    wordR_mu M hout, M.hexR_mu, one_smul, Matrix.one_mul]
  rfl

/-- The sign and the two matrices of a plaquette that crosses the mirror. -/
theorem plaqM_cross (M : Mirror dy dz m) (ε : Bool) {g : G} (h : M.lo g ≠ M.hi g) :
    ((hexL dy dz g).map (bS M ε)).prod = 1 ∧
      ((hexL dy dz g).map (bR M)).prod = ((hexL dy dz g).map (bL M)).prod := by
  obtain ⟨⟨a1, b1⟩, ⟨a3, b3⟩, ⟨a2, b2⟩, ⟨a5, b5⟩, ⟨a4, b4⟩, ⟨a6, b6⟩⟩ := M.hexSides g
  cases h1 : M.lo g <;> cases h2 : M.hi g
  · exact absurd (h1.trans h2.symm) h
  · rw [h1] at a1 b1 a2 a5 a6 b6
    rw [h2] at a3 b3 b2 b5 a4 b4
    have hfix : M.nu g = g := M.fix g (Or.inl (inLb_cut_lo h1 h2))
    have c2 : M.inL (locA dy (g + dy, 2)) ≠ M.inL (locB dz (g + dy, 2)) := by rw [a2, b2]; simp
    have c5 : M.inL (locA dy (g, 2)) ≠ M.inL (locB dz (g, 2)) := by rw [a5, b5]; simp
    have m1 : M.mu (g, 1) = (g + dy + dz, 0) := by rw [M.mu_y, hfix]
    have m6 : M.mu (g, 0) = (g + dz, 1) := by rw [M.mu_x, hfix]
    simp only [hexL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [bS_eq M ε (a1.trans b1.symm), bS_eq M ε (a3.trans b3.symm), bS_cut M ε c2,
      bS_cut M ε c5, bS_eq M ε (a4.trans b4.symm), bS_eq M ε (a6.trans b6.symm),
      bR_eq_bL_mu M a1 b1, m1, bR_in M a3 b3, bR_cut M c2, bR_cut M c5, bR_in M a4 b4,
      bR_eq_bL_mu M a6 b6, m6, bL_out M a1 b1, bL_cut M c2, bL_cut M c5, bL_out M a6 b6]
    exact ⟨by simp, by simp only [one_mul, mul_one]⟩
  · rw [h1] at a1 b1 a2 a5 a6 b6
    rw [h2] at a3 b3 b2 b5 a4 b4
    have hfix : M.nu g = g := M.fix g (Or.inr (inLb_cut_hi h1 h2))
    have c2 : M.inL (locA dy (g + dy, 2)) ≠ M.inL (locB dz (g + dy, 2)) := by rw [a2, b2]; simp
    have c5 : M.inL (locA dy (g, 2)) ≠ M.inL (locB dz (g, 2)) := by rw [a5, b5]; simp
    have m3 : M.mu (g + dy + dz, 0) = (g, 1) := by rw [M.mu_x, M.nu_dyz, hfix]
    have m4 : M.mu (g + dz, 1) = (g, 0) := by rw [M.mu_y, M.nu_dzy, hfix]
    simp only [hexL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [bS_eq M ε (a1.trans b1.symm), bS_eq M ε (a3.trans b3.symm), bS_cut M ε c2,
      bS_cut M ε c5, bS_eq M ε (a4.trans b4.symm), bS_eq M ε (a6.trans b6.symm),
      bR_in M a1 b1, bR_eq_bL_mu M a3 b3, m3, bR_cut M c2, bR_cut M c5, bR_eq_bL_mu M a4 b4, m4,
      bR_in M a6 b6, bL_out M a3 b3, bL_cut M c2, bL_cut M c5, bL_out M a4 b4]
    exact ⟨by simp, by simp only [one_mul, mul_one]⟩
  · exact absurd (h1.trans h2.symm) h

/-- **A plaquette that crosses the mirror** acts by one matrix on both sides. -/
theorem plaq_cross (M : Mirror dy dz m) (ε : Bool) {g : G} (h : M.lo g ≠ M.hi g)
    (Φ : Sq (LSite M → Bool)) :
    plaquette dy dz g (rpT M ε Φ) = rpT M ε (plaqM M g * Φ * (plaqM M g)ᵀ) := by
  obtain ⟨hs, hr⟩ := plaqM_cross M ε h
  rw [plaquette_hexL dy dz g M.dz_ne M.dyz_ne, wordAct, hs, hr, one_smul]
  rfl

end WordM

end PartD7

section PartD8

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## One mirror step

From a ground state with real entries that is a joint eigenvector of all plaquette operators, the two
reflected states give ground states that are again joint eigenvectors: the signs of one half are kept,
the other half carries their mirror image, and every plaquette that crosses the mirror reads `+1`. -/

section Absorb

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}

/-- A product of the operators `1 + W c` over a list absorbs `W i` for every `i` of the list, when
the `W` are commuting involutions. -/
theorem absorbProd (W : ι → Op V) (hs : ∀ i, W i * W i = 1) (hc : ∀ i j, Commute (W i) (W j))
    {l : List ι} {i : ι} (hi : i ∈ l) :
    W i * (l.map (fun c => 1 + W c)).prod = (l.map (fun c => 1 + W c)).prod := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [← mul_assoc, mul_add, mul_one, hs, add_comm]
    · have hcomm : Commute (W i) (1 + W c) := (Commute.one_right _).add_right (hc i c)
      rw [← mul_assoc, hcomm.eq, mul_assoc, ih hi']

theorem eig_one_of_fixed {U : Op V} {v : V} (h : U v = v) : eig U 1 v := by
  unfold eig
  rw [one_smul]
  exact h

end Absorb

section Step

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {dy dz : G} {m : ℕ} [NeZero m]

/-- A ground state with real entries on which the plaquette of every cell `g` reads `phase (b g)`
(`+1` where `b g` is false, `-1` where it is true). -/
def FluxGround (dy dz : G) (x y z e : ℝ) (b : G → Bool) : Prop :=
  ∃ f : Fock (Site G), f ≠ 0 ∧ isReal f ∧ eig (spinH dy dz x y z) e f ∧
    ∀ g, eig (plaquette dy dz g) (phase (b g)) f

/-- The flux pattern of the state reflected from the left half: the signs of the left half, their
mirror image on the mirror half, `+1` on the plaquettes that cross the mirror. -/
def Mirror.reflL (M : Mirror dy dz m) (b : G → Bool) (g : G) : Bool :=
  if M.lo g = M.hi g then (if M.lo g = true then b g else b (M.nu g)) else false

/-- The flux pattern of the state reflected from the mirror half. -/
def Mirror.reflR (M : Mirror dy dz m) (b : G → Bool) (g : G) : Bool :=
  if M.lo g = M.hi g then (if M.lo g = true then b (M.nu g) else b g) else false

/-- Positive semidefinite states stay so, and stay nonzero, under the projections on the `+1` part
of plaquettes that cross the mirror. -/
theorem projPSD (M : Mirror dy dz m) (ε : Bool) (l : List G) (hl : ∀ c ∈ l, M.lo c ≠ M.hi c)
    {Y : Sq (LSite M → Bool)} (hY : Y.PosSemidef) (h0 : Y ≠ 0) :
    ∃ Y' : Sq (LSite M → Bool), Y'.PosSemidef ∧ Y' ≠ 0 ∧
      (l.map (fun c => 1 + plaquette dy dz c)).prod (rpT M ε Y) = rpT M ε Y' := by
  induction l with
  | nil => exact ⟨Y, hY, h0, by simp⟩
  | cons c l ih =>
    obtain ⟨Y1, hY1, h1, e1⟩ := ih (fun c' hc' => hl c' (List.mem_cons.mpr (Or.inr hc')))
    refine ⟨Y1 + plaqM M c * Y1 * (plaqM M c)ᵀ, psd_conj_add hY1 _,
      psd_conj_add_ne_zero hY1 h1 _, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [Module.End.mul_apply, e1, LinearMap.add_apply, Module.End.one_apply,
      plaq_cross M ε (hl c (List.mem_cons.mpr (Or.inl rfl))), rpT_add]

/-- **Projection on the crossing plaquettes.** A positive semidefinite ground state of the matrix
picture that carries given signs on the plaquettes lying on one side of the mirror yields a ground
state with the same signs there and `+1` on every plaquette that crosses the mirror. -/
theorem crossProject (M : Mirror dy dz m) (ε : Bool) {x y z e : ℝ} (hy : dy ≠ 0)
    {Y : Sq (LSite M → Bool)} (hY : Y.PosSemidef) (h0 : Y ≠ 0)
    (hYe : eig (spinH dy dz x y z) e (rpT M ε Y)) (b' : G → Bool)
    (hside : ∀ g, M.lo g = M.hi g → eig (plaquette dy dz g) (phase (b' g)) (rpT M ε Y))
    (hcross : ∀ g, M.lo g ≠ M.hi g → b' g = false) :
    FluxGround dy dz x y z e b' := by
  have hz := M.dz_ne
  have hyz := M.dyz_ne
  obtain ⟨L, hL⟩ : ∃ L : List G, ∀ g, g ∈ L ↔ M.lo g ≠ M.hi g :=
    ⟨(Finset.univ.filter fun g => M.lo g ≠ M.hi g).toList, fun g => by simp⟩
  obtain ⟨Y', -, h0', e'⟩ := projPSD M ε L (fun c hc => (hL c).mp hc) hY h0
  have hs : ∀ g, plaquette dy dz g * plaquette dy dz g = 1 :=
    fun g => plaquette_sq dy dz g hy hz hyz
  have hc : ∀ g g', Commute (plaquette dy dz g) (plaquette dy dz g') :=
    fun g g' => plaquette_comm dy dz g g' hyz
  have hP : ∀ g, Commute (plaquette dy dz g) (L.map (fun c => 1 + plaquette dy dz c)).prod := by
    intro g
    apply Commute.list_prod_right
    intro A hA
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hA
    exact (Commute.one_right _).add_right (hc g c')
  have hH : Commute (spinH dy dz x y z) (L.map (fun c => 1 + plaquette dy dz c)).prod := by
    apply Commute.list_prod_right
    intro A hA
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hA
    exact (Commute.one_right _).add_right (plaquette_comm_spinH dy dz c' x y z).symm
  unfold FluxGround
  refine ⟨(L.map (fun c => 1 + plaquette dy dz c)).prod (rpT M ε Y), ?_, ?_, hYe.move hH,
    fun g => ?_⟩
  · rw [e']
    exact rpT_ne_zero h0'
  · rw [e']
    exact rpT_isReal M ε Y'
  · by_cases hg : M.lo g = M.hi g
    · exact (hside g hg).move (hP g)
    · rw [hcross g hg, show phase false = 1 from rfl]
      apply eig_one_of_fixed
      rw [← Module.End.mul_apply, absorbProd (plaquette dy dz) hs hc ((hL g).mpr hg)]

/-- **One mirror step.** For equal x and y couplings, from a real ground state that is a joint
eigenvector of the plaquettes with signs `b`, the two reflected states give real ground states that
are joint eigenvectors with the signs `M.reflL b` and `M.reflR b`. Here `e` is the least eigenvalue
of the spin Hamiltonian. -/
theorem mirrorStep (M : Mirror dy dz m) {x y : ℝ} (hxy : x = y) {z : ℝ} (hy : dy ≠ 0) {e : ℝ}
    (hmin : ∀ (E : ℝ) (f : Fock (Site G)), f ≠ 0 → eig (spinH dy dz x y z) E f → e ≤ E)
    {b : G → Bool} (hb : FluxGround dy dz x y z e b) :
    FluxGround dy dz x y z e (M.reflL b) ∧ FluxGround dy dz x y z e (M.reflR b) := by
  obtain ⟨f, hf0, hfr, hfe, hfw⟩ := hb
  obtain ⟨ε, hε⟩ := cutSign z
  obtain ⟨Φ, rfl⟩ := rpT_surj M ε f hfr
  obtain ⟨e', ⟨Φ0, hΦ0, hΦ0e⟩, hmin', hrefl⟩ := rpSpinGround M hxy hε
  have hee : e' = e := le_antisymm (hmin' e _ hf0 hfe) (hmin e' _ (rpT_ne_zero hΦ0) hΦ0e)
  rw [hee] at hrefl
  obtain ⟨hX, hX2⟩ := hrefl Φ hfe
  have hΦ : Φ ≠ 0 := fun h => hf0 (by rw [h, rpT_zero])
  have hleft : ∀ g, M.lo g = true → M.hi g = true → plaqM M g * Φ = phase (b g) • Φ :=
    fun g h1 h2 => (eig_rpT (plaq_left M ε h1 h2 Φ) _).mp (hfw g)
  have hright : ∀ g, M.lo g = false → M.hi g = false →
      Φ * (plaqM M (M.nu g))ᵀ = phase (b g) • Φ :=
    fun g h1 h2 => (eig_rpT (plaq_right M ε h1 h2 Φ) _).mp (hfw g)
  refine ⟨crossProject M ε hy (leftRoot_posSemidef Φ) (leftRoot_ne_zero hΦ) hX (M.reflL b) ?_
      (fun g hg => if_neg hg),
    crossProject M ε hy (leftRoot_posSemidef Φᵀ)
      (leftRoot_ne_zero fun h => hΦ (transpose_eq_zero.mp h)) hX2 (M.reflR b) ?_
      (fun g hg => if_neg hg)⟩
  · intro g hg
    have hr : M.reflL b g = if M.lo g = true then b g else b (M.nu g) := if_pos hg
    rw [hr]
    cases h1 : M.lo g
    · have h2 : M.hi g = false := by rw [← hg, h1]
      have hn1 : M.lo (M.nu g) = true := by rw [M.lo_nu, h2]; rfl
      have hn2 : M.hi (M.nu g) = true := by rw [M.hi_nu, h1]; rfl
      rw [if_neg Bool.false_ne_true]
      exact (eig_rpT (plaq_right M ε h1 h2 _) _).mpr (leftRoot_right (hleft (M.nu g) hn1 hn2))
    · have h2 : M.hi g = true := by rw [← hg, h1]
      rw [if_pos rfl]
      exact (eig_rpT (plaq_left M ε h1 h2 _) _).mpr (leftRoot_left (hleft g h1 h2))
  · intro g hg
    have hr : M.reflR b g = if M.lo g = true then b (M.nu g) else b g := if_pos hg
    rw [hr]
    cases h1 : M.lo g
    · have h2 : M.hi g = false := by rw [← hg, h1]
      have ht : plaqM M (M.nu g) * Φᵀ = phase (b g) • Φᵀ := by
        have h3 := congrArg Matrix.transpose (hright g h1 h2)
        rwa [transpose_mul, transpose_transpose, transpose_smul] at h3
      rw [if_neg Bool.false_ne_true]
      exact (eig_rpT (plaq_right M ε h1 h2 _) _).mpr (leftRoot_right ht)
    · have h2 : M.hi g = true := by rw [← hg, h1]
      have hn1 : M.lo (M.nu g) = false := by rw [M.lo_nu, h2]; rfl
      have hn2 : M.hi (M.nu g) = false := by rw [M.hi_nu, h1]; rfl
      have hr2 := hright (M.nu g) hn1 hn2
      rw [M.nu_nu] at hr2
      rw [if_pos rfl]
      exact (eig_rpT (plaq_left M ε h1 h2 _) _).mpr (leftRootT_left hr2)

end Step

end PartD8

section PartD9

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## The flux-free ground state

Lieb's flux theorem for Kitaev's honeycomb model at the level of the spins: for equal x and y
couplings on a torus with a two-circle mirror, the spin Hamiltonian has a ground state on which
every plaquette operator reads `+1`. -/

section Count

variable {G : Type} [AddCommGroup G] [Fintype G] {dy dz : G} {m : ℕ}

theorem phase_le_one (s : Bool) : phase s ≤ 1 := by cases s <;> simp [phase]

/-- **The counting step.** If a plaquette that crosses the mirror reads `-1`, the signs of the two
reflected patterns add up to strictly more than twice the signs of the pattern. -/
theorem stepGain (M : Mirror dy dz m) (b : G → Bool) {g0 : G} (hc : M.lo g0 ≠ M.hi g0)
    (h0 : b g0 = true) :
    2 * ∑ g, phase (b g) < (∑ g, phase (M.reflL b g)) + ∑ g, phase (M.reflR b g) := by
  have hν : ∑ g, phase (b (M.nu g)) = ∑ g, phase (b g) :=
    Equiv.sum_comp (Function.Involutive.toPerm M.nu M.nu_nu) (fun g => phase (b g))
  rw [two_mul]
  nth_rewrite 2 [← hν]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro g _
    by_cases h : M.lo g = M.hi g
    · by_cases h' : M.lo g = true
      · have e1 : M.reflL b g = b g := by
          unfold Mirror.reflL
          rw [if_pos h, if_pos h']
        have e2 : M.reflR b g = b (M.nu g) := by
          unfold Mirror.reflR
          rw [if_pos h, if_pos h']
        exact le_of_eq (by rw [e1, e2])
      · have e1 : M.reflL b g = b (M.nu g) := by
          unfold Mirror.reflL
          rw [if_pos h, if_neg h']
        have e2 : M.reflR b g = b g := by
          unfold Mirror.reflR
          rw [if_pos h, if_neg h']
        exact le_of_eq (by rw [e1, e2, add_comm])
    · have e1 : M.reflL b g = false := if_neg h
      have e2 : M.reflR b g = false := if_neg h
      rw [e1, e2, show phase false = 1 from rfl]
      linarith [phase_le_one (b g), phase_le_one (b (M.nu g))]
  · refine ⟨g0, Finset.mem_univ _, ?_⟩
    have e1 : M.reflL b g0 = false := if_neg hc
    have e2 : M.reflR b g0 = false := if_neg hc
    rw [e1, e2, h0, show phase true = -1 from rfl, show phase false = 1 from rfl]
    linarith [phase_le_one (b (M.nu g0))]

end Count

section Lieb

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {dy dz : G} {m : ℕ} [NeZero m]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- A sum of a real vector and a real multiple of a real vector is real. -/
theorem isReal_stable {v w u : Fock (Site G)} (hv : isReal v) (hw : isReal w) (r : ℝ)
    (hu : ∀ t, u t = v t + (r : ℂ) * w t) : isReal u := by
  intro t
  rw [hu t, Complex.add_im, Complex.mul_im, hv t, hw t, Complex.ofReal_im]
  ring

/-- A plaquette operator maps vectors with real entries to vectors with real entries. -/
theorem plaquette_isReal (M : Mirror dy dz m) (g : G) {v : Fock (Site G)} (hv : isReal v) :
    isReal (plaquette dy dz g v) := by
  obtain ⟨Φ, rfl⟩ := rpT_surj M false v hv
  rw [plaquette_hexL dy dz g M.dz_ne M.dyz_ne, wordAct]
  exact rpT_isReal M false _

/-- **The flux-free ground state.** For equal x and y couplings and every real z coupling, on a
torus with a two-circle mirror and `dy ≠ 0`: the spin Hamiltonian has a least real eigenvalue `e`, and
it has an eigenvector for `e` on which the plaquette operator of every cell reads `+1`. -/
theorem liebFluxFree (M : Mirror dy dz m) {x y : ℝ} (hxy : x = y) (z : ℝ) (hy : dy ≠ 0) :
    ∃ (e : ℝ) (f : Fock (Site G)), f ≠ 0 ∧ eig (spinH dy dz x y z) e f ∧
      (∀ g, eig (plaquette dy dz g) 1 f) ∧
      ∀ (E : ℝ) (f' : Fock (Site G)), f' ≠ 0 → eig (spinH dy dz x y z) E f' → e ≤ E := by
  classical
  have hz := M.dz_ne
  have hyz := M.dyz_ne
  obtain ⟨e, f0, hf0, hfr0, hfe0, hmin⟩ := spinGround M hxy z
  have hinit : ∃ b, FluxGround dy dz x y z e b := by
    obtain ⟨s, w, hw, hP, hj⟩ := jointSelect (plaquette dy dz)
      (fun g => plaquette_sq dy dz g hy hz hyz) (fun g g' => plaquette_comm dy dz g g' hyz)
      (fun u => isReal u ∧ eig (spinH dy dz x y z) e u)
      (fun g b u hu => ⟨isReal_stable hu.1 (plaquette_isReal M g hu.1) (phase b) (fun _ => rfl),
        hu.2.add ((hu.2.move (plaquette_comm_spinH dy dz g x y z).symm).scale _)⟩)
      hf0 ⟨hfr0, hfe0⟩
    refine ⟨s, ?_⟩
    unfold FluxGround
    exact ⟨w, hw, hP.1, hP.2, hj⟩
  obtain ⟨b0, hb0⟩ := hinit
  obtain ⟨b, hbmem, hbmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (FluxGround dy dz x y z e)) (fun b => ∑ g, phase (b g))
    ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩⟩
  have hbG : FluxGround dy dz x y z e b := (Finset.mem_filter.mp hbmem).2
  have hall : ∀ g, b g = false := by
    intro g0
    by_contra hne
    have h0 : b g0 = true := by simpa using hne
    obtain ⟨k, hk⟩ := M.exists_shift g0
    have hcross : (M.shift k).lo g0 ≠ (M.shift k).hi g0 := by
      unfold Mirror.lo Mirror.hi
      rw [hk, (inLb_at_m (m := m)).1, (inLb_at_m (m := m)).2]
      exact fun h => Bool.noConfusion h
    obtain ⟨hL, hR⟩ := mirrorStep (M.shift k) hxy hy hmin hbG
    have key := stepGain (M.shift k) b hcross h0
    have m1 : ∑ g, phase ((M.shift k).reflL b g) ≤ ∑ g, phase (b g) :=
      hbmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
    have m2 : ∑ g, phase ((M.shift k).reflR b g) ≤ ∑ g, phase (b g) :=
      hbmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
    linarith
  obtain ⟨f, hf, -, hfe, hfw⟩ := hbG
  refine ⟨e, f, hf, hfe, fun g => ?_, hmin⟩
  have h1 := hfw g
  rw [hall g, show phase false = 1 from rfl] at h1
  exact h1

end Lieb

end PartD9

section PartH3

open Matrix

/-! ## 12. The ground state and its gauge sector

The flux-free ground state of the spins, read through the exact solution: its energy is a level of
a gauge sector all of whose hexagon fluxes are `+1`, and it is the lowest level of that sector. -/

section GroundHead

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {dy dz : G} {m : ℕ} [NeZero m]

/-- **The ground state is flux-free and lies in a flux-free gauge sector.** For equal x and y
couplings and every real z coupling, on a torus with a two-circle mirror and `dy ≠ 0`: the spin
Hamiltonian has a least real eigenvalue `e`; it has an eigenvector for `e` on which the plaquette
operator of every cell reads `+1`; and `e` is a level of a gauge sector whose flux through every
hexagon is `+1`. -/
theorem groundFluxFree (M : Mirror dy dz m) {x y : ℝ} (hxy : x = y) (z : ℝ) (hy : dy ≠ 0) :
    ∃ (e : ℝ) (f : Fock (Site G)), f ≠ 0 ∧ eig (spinH dy dz x y z) e f ∧
      (∀ g, eig (plaquette dy dz g) 1 f) ∧
      (∀ (E : ℝ) (f' : Fock (Site G)), f' ≠ 0 → eig (spinH dy dz x y z) E f' → e ≤ E) ∧
      ∃ U : Gauge G, resolved dy dz maj x y z U e ∧ ∀ g, flux U (hexagon dy dz g) = 1 := by
  obtain ⟨e, f, hf, he, hw, hmin⟩ := liebFluxFree M hxy z hy
  obtain ⟨U, hU, hflux⟩ := spinFluxSector dy dz M.dyz_ne hf he hw
  exact ⟨e, f, hf, he, hw, hmin, U, hU, hflux⟩

/-- **The ground energy.** Under the same conditions, when the two shifts generate the cells: the
least eigenvalue `e` of the spin Hamiltonian is the lowest level of a gauge sector `U` whose flux
through every hexagon is `+1`. With `s` the singular values of the hopping matrix of `U`, `e` is
minus their sum (the vacuum energy of the sector) or that number plus twice the smallest of them;
and `e` is attained on a spin state on which every plaquette reads `+1`. -/
theorem groundEnergy (M : Mirror dy dz m) (hgen : AddSubgroup.closure ({dy, dz} : Set G) = ⊤)
    {x y : ℝ} (hxy : x = y) (z : ℝ) (hy : dy ≠ 0) :
    ∃ (e : ℝ) (U : Gauge G) (s : G → ℝ) (i : G),
      (∀ g, flux U (hexagon dy dz g) = 1) ∧ (∀ j, 0 ≤ s j) ∧ (∀ j, s i ≤ s j) ∧
      nuclear (hopping dy dz x y z U) = ∑ j, s j ∧
      (e = energy dy dz x y z U ∨ e = energy dy dz x y z U + 2 * s i) ∧
      (∃ f : Fock (Site G), f ≠ 0 ∧ eig (spinH dy dz x y z) e f ∧
        ∀ g, eig (plaquette dy dz g) 1 f) ∧
      ∀ (E : ℝ) (f' : Fock (Site G)), f' ≠ 0 → eig (spinH dy dz x y z) E f' → e ≤ E := by
  obtain ⟨e, f, hf, he, hw, hmin, U, hU, hflux⟩ := groundFluxFree M hxy z hy
  obtain ⟨s, i, e', hs, hi, hn, hval, hr, hfloor⟩ := sectorFloor dy dz majCAR majDim x y z U
  obtain ⟨f', hf', he', -⟩ := spinSector dy dz hgen M.dyz_ne hr
  have hee : e' = e := le_antisymm (hfloor e hU) (hmin e' f' hf' he')
  rw [hee] at hval
  exact ⟨e, U, s, i, hflux, hs, hi, hn, hval, ⟨f, hf, he, hw⟩, hmin⟩

end GroundHead

end PartH3

section PartD10

open Matrix

/-! ## 13. Mirror tori of every size

The torus with `n` cells in a row and `2 n k` rows, with the shifts `dy = (1, 0)` along a row and
`dz = (0, 1)` from a row to the next, has a mirror with two fixed circles. So the flux-free ground
state holds on tori of every such size. -/

section Family

variable (n k : ℕ)

/-- The row index read modulo `n`. -/
def rowCast : ZMod (2 * (n * k)) →+* ZMod n :=
  ZMod.castHom (show n ∣ 2 * (n * k) from (Dvd.intro k rfl).mul_left 2) (ZMod n)

/-- The reflection of the cells: `(a, b) ↦ (a - b, -b)`. -/
def nuProd (g : ZMod n × ZMod (2 * (n * k))) : ZMod n × ZMod (2 * (n * k)) :=
  (g.1 - rowCast n k g.2, -g.2)

theorem rowCast_halfRow : rowCast n k ((n * k : ℕ) : ZMod (2 * (n * k))) = 0 := by
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem halfRow_neg :
    -((n * k : ℕ) : ZMod (2 * (n * k))) = ((n * k : ℕ) : ZMod (2 * (n * k))) := by
  rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem mirrorProd_isMirror :
    IsMirror ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) (n * k) (nuProd n k) Prod.snd where
  nu_nu g := by
    refine Prod.ext ?_ (neg_neg g.2)
    change g.1 - rowCast n k g.2 - rowCast n k (-g.2) = g.1
    rw [map_neg, sub_neg_eq_add, sub_add_cancel]
  nu_dy g := by
    refine Prod.ext ?_ ?_
    · change g.1 + 1 - rowCast n k (g.2 + 0) = g.1 - rowCast n k g.2 + 1
      rw [add_zero, sub_add_eq_add_sub]
    · change -(g.2 + 0) = -g.2 + 0
      rw [add_zero, add_zero]
  nu_dz g := by
    refine Prod.ext ?_ ?_
    · change g.1 + 0 - rowCast n k (g.2 + 1) + 0 + 1 = g.1 - rowCast n k g.2
      rw [add_zero, add_zero, map_add, map_one, sub_add_eq_sub_sub, sub_add_cancel]
    · change -(g.2 + 1) + 1 + 0 = -g.2
      rw [add_zero, neg_add, neg_add_cancel_right]
  row_dy g := add_zero g.2
  row_dz _ := rfl
  row_nu _ := rfl
  fix g h := by
    rcases h with h | h
    · refine Prod.ext ?_ ?_
      · change g.1 - rowCast n k g.2 = g.1
        rw [h, map_zero, sub_zero]
      · change -g.2 = g.2
        rw [h, neg_zero]
    · refine Prod.ext ?_ ?_
      · change g.1 - rowCast n k g.2 = g.1
        rw [h, rowCast_halfRow, sub_zero]
      · change -g.2 = g.2
        rw [h, halfRow_neg]

/-- **Mirror tori of every size**: the torus of `n` cells in a row and `2 n k` rows is a mirror
torus. -/
def mirrorProd : Mirror ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) (n * k) :=
  ⟨(nuProd n k, Prod.snd), mirrorProd_isMirror n k⟩

/-- With at least two cells in a row the shift along a row is not trivial. -/
theorem prodShift_ne (hn : n ≠ 1) : ((1, 0) : ZMod n × ZMod (2 * (n * k))) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod n) = 0 := congrArg Prod.fst h
  exact hn (ZMod.one_eq_zero_iff.mp h1)

/-- The two shifts generate the cells. -/
theorem prodShift_gen [NeZero n] [NeZero k] :
    AddSubgroup.closure ({(1, 0), (0, 1)} : Set (ZMod n × ZMod (2 * (n * k)))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have h1 : ((1, 0) : ZMod n × ZMod (2 * (n * k))) ∈
      AddSubgroup.closure ({(1, 0), (0, 1)} : Set (ZMod n × ZMod (2 * (n * k)))) :=
    AddSubgroup.subset_closure (Set.mem_insert _ _)
  have h2 : ((0, 1) : ZMod n × ZMod (2 * (n * k))) ∈
      AddSubgroup.closure ({(1, 0), (0, 1)} : Set (ZMod n × ZMod (2 * (n * k)))) :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hg : g = g.1.val • ((1, 0) : ZMod n × ZMod (2 * (n * k))) + g.2.val • (0, 1) := by
    refine Prod.ext ?_ ?_
    · change g.1 = g.1.val • (1 : ZMod n) + g.2.val • (0 : ZMod n)
      rw [smul_zero, add_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · change g.2 = g.1.val • (0 : ZMod (2 * (n * k))) + g.2.val • (1 : ZMod (2 * (n * k)))
      rw [smul_zero, zero_add, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hg]
  exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h1 _) (AddSubgroup.nsmul_mem _ h2 _)

/-- **The flux-free ground state on tori of every size.** On the torus of `n ≥ 2` cells in a row and
`2 n k` rows (`k ≥ 1`), for equal x and y couplings and every real z coupling: the spin Hamiltonian
has a least real eigenvalue, attained on a state on which every plaquette reads `+1`. -/
theorem liebOnTori [NeZero n] [NeZero k] (hn : n ≠ 1) {x y : ℝ} (hxy : x = y) (z : ℝ) :
    ∃ (e : ℝ) (f : Fock (Site (ZMod n × ZMod (2 * (n * k))))), f ≠ 0 ∧
      eig (spinH ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) x y z) e f ∧
      (∀ g, eig (plaquette ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) g) 1 f) ∧
      ∀ (E : ℝ) (f' : Fock (Site (ZMod n × ZMod (2 * (n * k))))), f' ≠ 0 →
        eig (spinH ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) x y z) E f' → e ≤ E :=
  liebFluxFree (mirrorProd n k) hxy z (prodShift_ne n k hn)

/-- **The ground energy on tori of every size.** On the same tori the least eigenvalue of the spin
Hamiltonian is the lowest level of a gauge sector whose flux through every hexagon is `+1`: minus
the sum of the singular values of its hopping matrix, or that number plus twice the smallest of
them. -/
theorem groundOnTori [NeZero n] [NeZero k] (hn : n ≠ 1) {x y : ℝ} (hxy : x = y) (z : ℝ) :
    ∃ (e : ℝ) (U : Gauge (ZMod n × ZMod (2 * (n * k)))) (s : ZMod n × ZMod (2 * (n * k)) → ℝ)
      (i : ZMod n × ZMod (2 * (n * k))),
      (∀ g, flux U (hexagon ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) g) = 1) ∧
      (∀ j, 0 ≤ s j) ∧ (∀ j, s i ≤ s j) ∧
      nuclear (hopping ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) x y z U) = ∑ j, s j ∧
      (e = energy ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) x y z U ∨
        e = energy ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) x y z U + 2 * s i) ∧
      (∃ f : Fock (Site (ZMod n × ZMod (2 * (n * k)))), f ≠ 0 ∧
        eig (spinH ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) x y z) e f ∧
        ∀ g, eig (plaquette ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) g) 1 f) ∧
      ∀ (E : ℝ) (f' : Fock (Site (ZMod n × ZMod (2 * (n * k))))), f' ≠ 0 →
        eig (spinH ((1, 0) : ZMod n × ZMod (2 * (n * k))) (0, 1) x y z) E f' → e ≤ E :=
  groundEnergy (mirrorProd n k) (prodShift_gen n k) hxy z (prodShift_ne n k hn)

end Family

end PartD10

end W45_M0397

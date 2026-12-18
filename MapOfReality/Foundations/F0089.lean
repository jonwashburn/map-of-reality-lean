import Mathlib

/-!
# W44_F0089: three closed loops, inseparably linked, every pair unlinked

Catalog statement (F-0089): "Show three closed loops can be inseparably linked while every pair
of them is unlinked."

Everything below is built from the definitions of this file, on Mathlib only. The proof is in
space itself. No link diagram, no diagram move and no colouring is used, so neither of the two
earlier premises of this square (Reidemeister's theorem in its sliced form; the reading of the
diagrams as loops in space) is used.

## Setting (definitions, not results)

* `Space`: `ℝ × ℝ × ℝ` with its usual topology.
* `ring1`, `ring2`, `ring3`: three rectangles of sides 4 and 2 centred at the origin, one in
  each coordinate plane (`rect`): ring 1 in `z = 0` long along `x`, ring 2 in `x = 0` long along
  `y`, ring 3 in `y = 0` long along `z`. Each passes through the next: this is the rectangular
  drawing of the Borromean rings.
* `IsLoop L`: `L` is the image of the unit circle under a continuous one-to-one map.
* `PulledApart A B` (the reading of "the pair is unlinked"): there is an ambient isotopy, a
  family `h t` of homeomorphisms of space, continuous in `t` and the point together and with
  continuous inverses, starting at the identity, such that `h 1` carries `A` and `B` to opposite
  sides of a plane.
* `Separable A B`: some homeomorphism of space carries `A` and `B` to opposite sides of a plane.
  "Inseparably linked" is read as: no ring is `Separable` from the union of the other two. The
  last member of an ambient isotopy is a homeomorphism (`separable_of_pulledApart`), so this also
  rules out every ambient isotopy.

## What is proved

* `isLoop_ring1`, `isLoop_ring2`, `isLoop_ring3`: each ring is a closed loop.
* `disjoint_12`, `disjoint_23`, `disjoint_31`: no two rings meet.
* `pulledApart_12`, `pulledApart_23`, `pulledApart_31`: every pair of rings can be pulled apart.
  The isotopy is written out (`slide`): space slides along one axis by an amount that depends
  only on the other two coordinates, -3 on the shadow of one ring and 3 on the shadow of the
  other.
* `ring3_loop_not_contractible`: the loop once around ring 3 cannot be contracted to a point in
  the complement of rings 1 and 2.
* `not_separable_ring3`, `not_separable_ring1`, `not_separable_ring2`: no ring can be separated
  from the other two.
* `F0089` collects these. `three_loops` is the plain existence statement.

## How the inseparability is proved

Ring 1 spans a flat rectangle. Ring 2 spans half of the surface of a box (the half with
`0 < x`), which stays clear of that flat rectangle. `g1` and `g2` are the angles around ring 1
and ring 2, squeezed so that each is zero outside a thin layer around its sheet, and the two
layers do not meet. Along a loop that avoids both rings, lift `g1` to a real number and use its
whole part (the number of times the loop has passed up through the first sheet) to weigh `g2`.
The weighted angle is again a loop of angles, and when the loop is contracted off both rings
its real lift must end where it starts (`lift_end_zero`: homotopy lifting and the monodromy
theorem for the covering of the circle by the line, both from Mathlib). The loop around ring 3
passes through the second sheet once at weight -1 and once at weight 0, so its lift ends one
whole turn from where it starts (`lift2`, `lift2_coe`). Hence it cannot be contracted
(`ring3_loop_not_contractible`). If a homeomorphism of space put ring 3 and the other two on
opposite sides of a plane, the loop could be drawn back along straight lines on its own side,
which would contract it off the other two (`not_separable_ring3`). Turning the axes (`cyc`)
carries the statement to the other two rings.

## Scope (read before using)

* The loops are rectangles, not round rings. Nothing here says which other drawings of three
  loops have the same property.
* "Unlinked" and "inseparably linked" are the two definitions above. A separation is by a plane
  after a homeomorphism of space. A separation by a wild surface that no homeomorphism of space
  flattens is outside the definition and is not treated.
* For a ring and the other two, more is proved than that they cannot be separated: the loop
  around the ring cannot be contracted in the complement of the other two. The file does not
  compute the group of loops of that complement, and it proves nothing about link diagrams,
  their moves or their colourings.
-/

open unitInterval

namespace W44_F0089

/-! ## Space and the circle of angles -/

/-- Space: three real coordinates `(x, y, z)`. -/
abbrev Space := ℝ × ℝ × ℝ

/-- The circle of angles: the reals modulo one. -/
abbrev Ang := AddCircle (1 : ℝ)

/-! ## Two small facts about whole numbers of turns -/

theorem exists_int_of_coe_eq_zero (x : ℝ) (h : (x : Ang) = 0) : ∃ m : ℤ, x = m := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  exact ⟨n, by rw [← hn]; simp⟩

theorem round_eventually {α : Type*} [TopologicalSpace α] (T : α → ℝ) (a : α) (m : ℤ)
    (hT : ContinuousAt T a) (hm : T a = m) : ∀ᶠ b in nhds a, round (T b) = m := by
  have h1 : ∀ᶠ b in nhds a, T b ∈ Set.Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
    hT.eventually_mem (Ioo_mem_nhds (by rw [hm]; linarith) (by rw [hm]; linarith))
  filter_upwards [h1] with b hb
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith [hb.1, hb.2]

/-! ## The topological core

Two angle functions `g1`, `g2` on space, continuous away from the sets `L1`, `L2`, such that at
every point one of them vanishes (near the point, for `g2`). A loop `γ` based at `x0` with a
real lift `t1` of `g1` along it. Then `s ↦ round (t1 s) • g2 (γ s)` is a loop of angles, and if
`γ` can be contracted to `x0` without touching `L1` or `L2`, every real lift of that loop of
angles ends where it starts. The proof lifts `g1` along the contraction (homotopy lifting for
the covering of the circle by the line), reads off a contraction of the loop of angles, and
applies the monodromy theorem. -/

theorem lift_end_zero
    (g1 g2 : Space → Ang) (q : Space → ℝ) (L1 L2 : Set Space)
    (hq : Continuous q)
    (hg1 : ∀ p, p ∉ L1 → ContinuousAt g1 p) (hg2 : ∀ p, p ∉ L2 → ContinuousAt g2 p)
    (v2 : ∀ p, q p < -(2 / 5) → g2 p = 0) (v1 : ∀ p, -(2 / 5) ≤ q p → g1 p = 0)
    (γ : C(I, Space)) (x0 : Space) (hx2 : g2 x0 = 0)
    (t1 : C(I, ℝ)) (ht1 : ∀ s, ((t1 s : ℝ) : Ang) = g1 (γ s))
    (F : C(I × I, Space)) (F0 : ∀ s, F (0, s) = γ s) (F1 : ∀ s, F (1, s) = x0)
    (Fl : ∀ t, F (t, 0) = x0) (Fr : ∀ t, F (t, 1) = x0)
    (Fav : ∀ a, F a ∉ L1 ∪ L2)
    (Λ : C(I, ℝ)) (hΛ : ∀ s, ((Λ s : ℝ) : Ang) = round (t1 s) • g2 (γ s)) (hΛ0 : Λ 0 = 0) :
    Λ 1 = 0 := by
  have cov : IsCoveringMap ((↑) : ℝ → Ang) := AddCircle.isCoveringMap_coe 1
  have hHc : Continuous fun a : I × I => g1 (F a) :=
    continuous_iff_continuousAt.mpr fun a =>
      (hg1 (F a) fun h => Fav a (Or.inl h)).comp F.continuous.continuousAt
  obtain ⟨H, hH⟩ : ∃ H : C(I × I, Ang), ∀ a, H a = g1 (F a) := ⟨⟨_, hHc⟩, fun _ => rfl⟩
  have H0 : ∀ s, H (0, s) = ((t1 s : ℝ) : Ang) := fun s => by rw [hH, F0, ht1]
  obtain ⟨T, hT, hT0⟩ : ∃ T : C(I × I, ℝ),
      (∀ a, ((T a : ℝ) : Ang) = g1 (F a)) ∧ ∀ s, T (0, s) = t1 s :=
    ⟨cov.liftHomotopy H t1 H0,
      fun a => (congrFun (cov.liftHomotopy_lifts H t1 H0) a).trans (hH a),
      fun s => cov.liftHomotopy_zero H t1 H0 s⟩
  have hΦ : Continuous fun a : I × I => round (T a) • g2 (F a) := by
    refine continuous_iff_continuousAt.mpr fun a => ?_
    by_cases hqa : q (F a) < -(2 / 5)
    · have hev : ∀ᶠ b in nhds a, q (F b) < -(2 / 5) :=
        (isOpen_lt (hq.comp F.continuous) continuous_const).mem_nhds hqa
      have hz : ∀ᶠ b in nhds a, round (T b) • g2 (F b) = 0 := by
        filter_upwards [hev] with b hb
        rw [v2 (F b) hb, smul_zero]
      exact Filter.EventuallyEq.continuousAt hz
    · obtain ⟨m, hm⟩ :=
        exists_int_of_coe_eq_zero (T a) ((hT a).trans (v1 (F a) (not_lt.mp hqa)))
      have hev := round_eventually T a m T.continuous.continuousAt hm
      have hc : ContinuousAt (fun b : I × I => m • g2 (F b)) a :=
        ((continuous_zsmul m).continuousAt).comp
          ((hg2 (F a) fun h => Fav a (Or.inr h)).comp F.continuous.continuousAt)
      refine hc.congr ?_
      filter_upwards [hev] with b hb
      rw [hb]
  have e0 : ∀ s, round (T (0, s)) • g2 (F (0, s)) = round (t1 s) • g2 (γ s) := fun s => by
    rw [hT0, F0]
  have hφ : Continuous fun s : I => round (t1 s) • g2 (γ s) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).congr e0
  have hom : (⟨fun s => round (t1 s) • g2 (γ s), hφ⟩ : C(I, Ang)).HomotopicRel
      (ContinuousMap.const I 0) {0, 1} :=
    ⟨{ toFun := fun a => round (T a) • g2 (F a)
       continuous_toFun := hΦ
       map_zero_left := e0
       map_one_left := fun s => by
         show round (T (1, s)) • g2 (F (1, s)) = 0
         rw [F1, hx2, smul_zero]
       prop' := fun t x hx => by
         simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
         rcases hx with rfl | rfl
         · show round (T (t, 0)) • g2 (F (t, 0)) = round (t1 0) • g2 (γ 0)
           rw [Fl, hx2, smul_zero, ← F0, Fl, hx2, smul_zero]
         · show round (T (t, 1)) • g2 (F (t, 1)) = round (t1 1) • g2 (γ 1)
           rw [Fr, hx2, smul_zero, ← F0, Fr, hx2, smul_zero] }⟩
  have h0 : (⟨fun s => round (t1 s) • g2 (γ s), hφ⟩ : C(I, Ang)) 0 = ((0 : ℝ) : Ang) := by
    show round (t1 0) • g2 (γ 0) = ((0 : ℝ) : Ang)
    rw [← F0, Fl, hx2, smul_zero]
    rfl
  have h1 : (ContinuousMap.const I (0 : Ang)) 0 = ((0 : ℝ) : Ang) := rfl
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hom 0 h0 h1
  rw [cov.liftPath_const] at key
  have hΛeq : Λ = cov.liftPath ⟨fun s => round (t1 s) • g2 (γ s), hφ⟩ 0 h0 :=
    (cov.eq_liftPath_iff' h0).mpr ⟨funext hΛ, hΛ0⟩
  have fin : Λ 1 = (ContinuousMap.const I (0 : ℝ)) 1 := by rw [hΛeq, key]
  exact fin

/-! ## Clamps and ramps -/

/-- Clamp a real number to the unit interval. -/
noncomputable def clamp (v : ℝ) : ℝ := max 0 (min 1 v)

theorem clamp_of_nonpos {v : ℝ} (h : v ≤ 0) : clamp v = 0 := by
  unfold clamp
  rw [max_eq_left]
  exact (min_le_right 1 v).trans h

theorem clamp_of_one_le {v : ℝ} (h : 1 ≤ v) : clamp v = 1 := by
  unfold clamp
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem clamp_of_mem {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : clamp v = v := by
  unfold clamp
  rw [min_eq_right h1, max_eq_right h0]

theorem clamp_nonneg (v : ℝ) : 0 ≤ clamp v := le_max_left 0 _

theorem clamp_le_one (v : ℝ) : clamp v ≤ 1 := max_le zero_le_one (min_le_left 1 v)

theorem clamp_mono {u v : ℝ} (h : u ≤ v) : clamp u ≤ clamp v :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The ramp across a sheet with half-width `δ`: 0 where `t ≤ -δ`, 1 where `δ ≤ t`. -/
noncomputable def ramp (t δ : ℝ) : ℝ := clamp ((t + δ) / (2 * δ))

theorem ramp_of_le {t δ : ℝ} (hδ : 0 ≤ δ) (h : t ≤ -δ) : ramp t δ = 0 :=
  clamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_of_ge {t δ : ℝ} (hδ : 0 < δ) (h : δ ≤ t) : ramp t δ = 1 :=
  clamp_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

theorem ramp_zero (t : ℝ) : ramp t 0 = 0 := by
  rw [ramp, mul_zero, div_zero]
  exact clamp_of_nonpos le_rfl

/-- The angle read across a sheet: `t` is the coordinate across the sheet and `d` the depth from
its rim (the sheet is where `t = 0` and `0 < d`, the rim is where `t = 0` and `d = 0`). -/
noncomputable def turn (t d : ℝ) : Ang := ((ramp t (max 0 d / 8) : ℝ) : Ang)

theorem turn_eq_zero (t d : ℝ) (h : max 0 d / 8 ≤ |t|) : turn t d = 0 := by
  have hδ : 0 ≤ max 0 d / 8 := div_nonneg (le_max_left 0 d) (by norm_num)
  rcases le_abs.mp h with h1 | h1
  · rcases hδ.eq_or_lt with h0 | h0
    · unfold turn
      rw [← h0, ramp_zero]
      rfl
    · unfold turn
      rw [ramp_of_ge h0 h1]
      exact AddCircle.coe_period 1
  · unfold turn
    rw [ramp_of_le hδ (by linarith)]
    rfl

theorem continuous_halfwidth : Continuous fun u : ℝ => max 0 u / 8 :=
  (continuous_const.max continuous_id).div_const 8

/-- The angle across a sheet is continuous away from the rim. -/
theorem continuousAt_turn {α : Type*} [TopologicalSpace α] (t d : α → ℝ) (a : α)
    (ht : ContinuousAt t a) (hd : ContinuousAt d a) (h : ¬(t a = 0 ∧ d a = 0)) :
    ContinuousAt (fun b => turn (t b) (d b)) a := by
  have hδc : ContinuousAt (fun b => max 0 (d b) / 8) a :=
    continuous_halfwidth.continuousAt.comp hd
  rcases lt_trichotomy (d a) 0 with hneg | hzero | hpos
  · have hev : ∀ᶠ b in nhds a, d b < 0 := hd.eventually_lt continuousAt_const hneg
    have hz : ∀ᶠ b in nhds a, turn (t b) (d b) = 0 := by
      filter_upwards [hev] with b hb
      refine turn_eq_zero _ _ ?_
      rw [max_eq_left hb.le, zero_div]
      exact abs_nonneg _
    exact Filter.EventuallyEq.continuousAt hz
  · have hta : 0 < |t a| := abs_pos.mpr fun h0 => h ⟨h0, hzero⟩
    have hval : max 0 (d a) / 8 < |t a| := by
      rw [hzero, max_self, zero_div]
      exact hta
    have hev : ∀ᶠ b in nhds a, max 0 (d b) / 8 < |t b| := hδc.eventually_lt ht.abs hval
    have hz : ∀ᶠ b in nhds a, turn (t b) (d b) = 0 := by
      filter_upwards [hev] with b hb
      exact turn_eq_zero _ _ hb.le
    exact Filter.EventuallyEq.continuousAt hz
  · have hne : 2 * (max 0 (d a) / 8) ≠ 0 := by
      rw [max_eq_right hpos.le]
      exact ne_of_gt (by linarith)
    exact (AddCircle.continuous_mk' 1).continuousAt.comp
      (continuous_clamp.continuousAt.comp ((ht.add hδc).div (continuousAt_const.mul hδc) hne))

/-! ## The three rings and the two angles -/

/-- The model rectangle: in the plane `c = 0`, with `|a| ≤ 2` and `|b| ≤ 1`. -/
def rect (a b c : ℝ) : Prop := c = 0 ∧ max (|a| / 2) |b| = 1

/-- Ring 1 lies in the plane `z = 0`, long along `x`. -/
def ring1 : Set Space := {p | rect p.1 p.2.1 p.2.2}

/-- Ring 2 lies in the plane `x = 0`, long along `y`. -/
def ring2 : Set Space := {p | rect p.2.1 p.2.2 p.1}

/-- Ring 3 lies in the plane `y = 0`, long along `z`. -/
def ring3 : Set Space := {p | rect p.2.2 p.1 p.2.1}

/-- How deep a point sits inside the flat rectangle spanned by ring 1, seen along `z`. -/
noncomputable def depth1 (p : Space) : ℝ := 1 - max (|p.1| / 2) |p.2.1|

/-- The box function: zero on the surface of the box `|x| ≤ 4`, `|y| ≤ 2`, `|z| ≤ 1`. -/
noncomputable def box (p : Space) : ℝ := max (|p.1| / 4) (max (|p.2.1| / 2) |p.2.2|) - 1

/-- The angle around ring 1, read across the flat rectangle it spans. -/
noncomputable def g1 (p : Space) : Ang := turn p.2.2 (depth1 p)

/-- The angle around ring 2, read across the half of the box surface where `0 < x`. -/
noncomputable def g2 (p : Space) : Ang := turn (box p) p.1

theorem continuous_depth1 : Continuous depth1 :=
  continuous_const.sub ((continuous_fst.abs.div_const 2).max continuous_snd.fst.abs)

theorem continuous_box : Continuous box :=
  ((continuous_fst.abs.div_const 4).max
    ((continuous_snd.fst.abs.div_const 2).max continuous_snd.snd.abs)).sub continuous_const

theorem continuousAt_g1 (p : Space) (hp : p ∉ ring1) : ContinuousAt g1 p :=
  continuousAt_turn (fun p : Space => p.2.2) depth1 p continuous_snd.snd.continuousAt
    continuous_depth1.continuousAt fun h => hp ⟨h.1, (sub_eq_zero.mp h.2).symm⟩

theorem continuousAt_g2 (p : Space) (hp : p ∉ ring2) : ContinuousAt g2 p :=
  continuousAt_turn box (fun p : Space => p.1) p continuous_box.continuousAt
    continuous_fst.continuousAt fun h => hp ⟨h.2, by
      have hx : p.1 = 0 := h.2
      have hb : box p = 0 := h.1
      unfold box at hb
      rw [hx, abs_zero, zero_div, max_eq_right (le_max_of_le_right (abs_nonneg _))] at hb
      linarith⟩

/-- Away from the thin shell around the half box surface the angle around ring 2 is zero. -/
theorem g2_eq_zero_of_box_lt (p : Space) (h : box p < -(2 / 5)) : g2 p = 0 := by
  refine turn_eq_zero _ _ ?_
  have h1 : |p.1| / 4 ≤ box p + 1 := by
    unfold box
    linarith [le_max_left (|p.1| / 4) (max (|p.2.1| / 2) |p.2.2|)]
  have h2 : max 0 p.1 ≤ |p.1| := max_le (abs_nonneg _) (le_abs_self _)
  rw [abs_of_neg (by linarith : box p < 0)]
  linarith

/-- Away from the thin lens around the flat rectangle the angle around ring 1 is zero. -/
theorem g1_eq_zero_of_box_ge (p : Space) (h : -(2 / 5) ≤ box p) : g1 p = 0 := by
  refine turn_eq_zero _ _ ?_
  by_contra hcon
  rw [not_le] at hcon
  have hd : 0 < depth1 p := by
    by_contra hd
    rw [max_eq_left (not_lt.mp hd), zero_div] at hcon
    exact absurd hcon (not_lt.mpr (abs_nonneg _))
  rw [max_eq_right hd.le] at hcon
  have hd1 : depth1 p ≤ 1 := by
    unfold depth1
    linarith [le_max_right (|p.1| / 2) |p.2.1|, abs_nonneg p.2.1]
  have hm : max (|p.1| / 2) |p.2.1| < 1 := by
    unfold depth1 at hd
    linarith
  have hx : |p.1| / 2 < 1 := (le_max_left _ _).trans_lt hm
  have hy : |p.2.1| < 1 := (le_max_right _ _).trans_lt hm
  have hb : box p < -(1 / 2) := by
    unfold box
    have hlt : max (|p.1| / 4) (max (|p.2.1| / 2) |p.2.2|) < 1 / 2 :=
      max_lt (by linarith) (max_lt (by linarith) (by linarith))
    linarith
  linarith

/-! ## The loop around ring 3 -/

/-- First coordinate of the loop around ring 3. -/
noncomputable def loopX (s : ℝ) : ℝ := 1 - 2 * clamp (4 * s) + 2 * clamp (4 * s - 2)

/-- Third coordinate of the loop around ring 3. -/
noncomputable def loopZ (s : ℝ) : ℝ := 2 - 4 * clamp (4 * s - 1) + 4 * clamp (4 * s - 3)

theorem continuous_loopX : Continuous loopX :=
  (continuous_const.sub (continuous_const.mul
    (continuous_clamp.comp (continuous_const.mul continuous_id)))).add
    (continuous_const.mul
      (continuous_clamp.comp ((continuous_const.mul continuous_id).sub continuous_const)))

theorem continuous_loopZ : Continuous loopZ :=
  (continuous_const.sub (continuous_const.mul
    (continuous_clamp.comp ((continuous_const.mul continuous_id).sub continuous_const)))).add
    (continuous_const.mul
      (continuous_clamp.comp ((continuous_const.mul continuous_id).sub continuous_const)))

/-- Along the top, from `(1, 0, 2)` to `(-1, 0, 2)`. -/
theorem loop_q1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : loopX s = 1 - 8 * s ∧ loopZ s = 2 := by
  unfold loopX loopZ
  rw [clamp_of_mem (by linarith : 0 ≤ 4 * s) (by linarith : 4 * s ≤ 1),
    clamp_of_nonpos (by linarith : 4 * s - 2 ≤ 0), clamp_of_nonpos (by linarith : 4 * s - 1 ≤ 0),
    clamp_of_nonpos (by linarith : 4 * s - 3 ≤ 0)]
  constructor <;> ring

/-- Down the left side, from `(-1, 0, 2)` to `(-1, 0, -2)`. -/
theorem loop_q2 {s : ℝ} (h0 : 1 / 4 ≤ s) (h1 : s ≤ 1 / 2) :
    loopX s = -1 ∧ loopZ s = 6 - 16 * s := by
  unfold loopX loopZ
  rw [clamp_of_one_le (by linarith : 1 ≤ 4 * s), clamp_of_nonpos (by linarith : 4 * s - 2 ≤ 0),
    clamp_of_mem (by linarith : 0 ≤ 4 * s - 1) (by linarith : 4 * s - 1 ≤ 1),
    clamp_of_nonpos (by linarith : 4 * s - 3 ≤ 0)]
  constructor <;> ring

/-- Along the bottom, from `(-1, 0, -2)` to `(1, 0, -2)`. -/
theorem loop_q3 {s : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 3 / 4) :
    loopX s = 8 * s - 5 ∧ loopZ s = -2 := by
  unfold loopX loopZ
  rw [clamp_of_one_le (by linarith : 1 ≤ 4 * s),
    clamp_of_mem (by linarith : 0 ≤ 4 * s - 2) (by linarith : 4 * s - 2 ≤ 1),
    clamp_of_one_le (by linarith : 1 ≤ 4 * s - 1), clamp_of_nonpos (by linarith : 4 * s - 3 ≤ 0)]
  constructor <;> ring

/-- Up the right side, from `(1, 0, -2)` to `(1, 0, 2)`. -/
theorem loop_q4 {s : ℝ} (h0 : 3 / 4 ≤ s) (h1 : s ≤ 1) :
    loopX s = 1 ∧ loopZ s = 16 * s - 14 := by
  unfold loopX loopZ
  rw [clamp_of_one_le (by linarith : 1 ≤ 4 * s), clamp_of_one_le (by linarith : 1 ≤ 4 * s - 2),
    clamp_of_one_le (by linarith : 1 ≤ 4 * s - 1),
    clamp_of_mem (by linarith : 0 ≤ 4 * s - 3) (by linarith : 4 * s - 3 ≤ 1)]
  constructor <;> ring

theorem abs_loopX_le (s : ℝ) : |loopX s| ≤ 1 := by
  unfold loopX
  rw [abs_le]
  constructor <;>
    linarith [clamp_nonneg (4 * s - 2), clamp_le_one (4 * s),
      clamp_mono (by linarith : 4 * s - 2 ≤ 4 * s)]

/-- The loop once around ring 3 from its corner `(1, 0, 2)`: along the top to `(-1, 0, 2)`, down
to `(-1, 0, -2)`, along the bottom to `(1, 0, -2)` and up again. -/
noncomputable def loop3 : C(I, Space) :=
  ⟨fun s => (loopX s, 0, loopZ s),
    (continuous_loopX.comp continuous_subtype_val).prodMk
      (continuous_const.prodMk (continuous_loopZ.comp continuous_subtype_val))⟩

/-- The corner of ring 3 where the loop starts and ends. -/
def corner : Space := (1, 0, 2)

theorem loop3_zero : loop3 0 = corner := by
  obtain ⟨hx, hz⟩ := loop_q1 (le_refl (0 : ℝ)) (by norm_num)
  show ((loopX 0, 0, loopZ 0) : Space) = (1, 0, 2)
  rw [hx, hz]
  norm_num

theorem loop3_one : loop3 1 = corner := by
  obtain ⟨hx, hz⟩ := loop_q4 (by norm_num : (3 : ℝ) / 4 ≤ 1) (le_refl (1 : ℝ))
  show ((loopX 1, 0, loopZ 1) : Space) = (1, 0, 2)
  rw [hx, hz]
  norm_num

theorem rect_of_long {a b : ℝ} (ha : |a| = 2) (hb : |b| ≤ 1) : max (|a| / 2) |b| = 1 := by
  rw [ha, max_eq_left (by linarith)]
  norm_num

theorem rect_of_short {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| = 1) : max (|a| / 2) |b| = 1 := by
  rw [hb, max_eq_right (by linarith)]

/-- The loop runs on ring 3. -/
theorem loop3_mem (s : I) : loop3 s ∈ ring3 := by
  have h0 : (0 : ℝ) ≤ s := s.2.1
  have h1 : (s : ℝ) ≤ 1 := s.2.2
  refine ⟨rfl, ?_⟩
  show max (|loopZ s| / 2) |loopX s| = 1
  rcases le_total (s : ℝ) (1 / 4) with hA | hA
  · obtain ⟨hx, hz⟩ := loop_q1 h0 hA
    rw [hx, hz]
    exact rect_of_long (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rcases le_total (s : ℝ) (1 / 2) with hB | hB
    · obtain ⟨hx, hz⟩ := loop_q2 hA hB
      rw [hx, hz]
      exact rect_of_short (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)
    · rcases le_total (s : ℝ) (3 / 4) with hC | hC
      · obtain ⟨hx, hz⟩ := loop_q3 hB hC
        rw [hx, hz]
        exact rect_of_long (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
      · obtain ⟨hx, hz⟩ := loop_q4 hC h1
        rw [hx, hz]
        exact rect_of_short (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)

/-! ## The two real lifts along the loop -/

theorem depth_loop (s : ℝ) : 1 / 2 ≤ depth1 (loopX s, 0, loopZ s) := by
  have h := abs_loopX_le s
  show 1 / 2 ≤ 1 - max (|loopX s| / 2) |(0 : ℝ)|
  rw [abs_zero, max_eq_left (by positivity)]
  linarith

/-- The real lift of the angle around ring 1 along the loop: `-1` below the flat rectangle of
ring 1 and `0` above it. -/
noncomputable def lift1 (s : ℝ) : ℝ :=
  ramp (loopZ s) (max 0 (depth1 (loopX s, 0, loopZ s)) / 8) - 1

theorem continuous_lift1 : Continuous lift1 := by
  have hδ : Continuous fun s : ℝ => max 0 (depth1 (loopX s, 0, loopZ s)) / 8 :=
    (continuous_const.max (continuous_depth1.comp
      (continuous_loopX.prodMk (continuous_const.prodMk continuous_loopZ)))).div_const 8
  have hne : ∀ s : ℝ, 2 * (max 0 (depth1 (loopX s, 0, loopZ s)) / 8) ≠ 0 := fun s => by
    have h := depth_loop s
    rw [max_eq_right (by linarith)]
    exact ne_of_gt (by linarith)
  exact (continuous_clamp.comp
    ((continuous_loopZ.add hδ).div (continuous_const.mul hδ) hne)).sub continuous_const

theorem lift1_coe (s : ℝ) : ((lift1 s : ℝ) : Ang) = g1 (loopX s, 0, loopZ s) := by
  show ((ramp (loopZ s) (max 0 (depth1 (loopX s, 0, loopZ s)) / 8) - 1 : ℝ) : Ang) =
    ((ramp (loopZ s) (max 0 (depth1 (loopX s, 0, loopZ s)) / 8) : ℝ) : Ang)
  rw [AddCircle.coe_sub, AddCircle.coe_period (1 : ℝ), sub_zero]

theorem depth_right (z : ℝ) : max 0 (depth1 ((1 : ℝ), (0 : ℝ), z)) / 8 = 1 / 16 := by
  show max 0 (1 - max (|(1 : ℝ)| / 2) |(0 : ℝ)|) / 8 = 1 / 16
  rw [abs_one, abs_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
  norm_num

/-- Low on the right side the lift of the angle around ring 1 is `-1`. -/
theorem lift1_low {s : ℝ} (h0 : 3 / 4 ≤ s) (h1 : s ≤ 27 / 32) : lift1 s = ((-1 : ℤ) : ℝ) := by
  obtain ⟨hx, hz⟩ := loop_q4 h0 (by linarith)
  unfold lift1
  rw [hx, hz, depth_right,
    ramp_of_le (by norm_num : (0 : ℝ) ≤ 1 / 16) (by linarith : 16 * s - 14 ≤ -(1 / 16))]
  norm_num

/-- High on the right side the lift of the angle around ring 1 is `0`. -/
theorem lift1_high {s : ℝ} (h0 : 29 / 32 ≤ s) (h1 : s ≤ 1) : lift1 s = 0 := by
  obtain ⟨hx, hz⟩ := loop_q4 (by linarith) h1
  unfold lift1
  rw [hx, hz, depth_right,
    ramp_of_ge (by norm_num : (0 : ℝ) < 1 / 16) (by linarith : 1 / 16 ≤ 16 * s - 14)]
  norm_num

/-- Where ring 3 runs far from the box surface, or behind it, the angle around ring 2 is zero. -/
theorem g2_zero_far (x z : ℝ) (hx : |x| ≤ 1) (hz : |z| = 2) : g2 (x, 0, z) = 0 := by
  have hb : box (x, 0, z) = 1 := by
    show max (|x| / 4) (max (|(0 : ℝ)| / 2) |z|) - 1 = 1
    rw [hz, abs_zero, zero_div, max_eq_right (by norm_num : (0 : ℝ) ≤ 2),
      max_eq_right (by linarith)]
    norm_num
  refine turn_eq_zero _ _ ?_
  rw [hb, abs_one]
  have h2 : max 0 x ≤ |x| := max_le (abs_nonneg _) (le_abs_self _)
  show max 0 x / 8 ≤ 1
  linarith

theorem g2_zero_left (z : ℝ) : g2 (-1, 0, z) = 0 := by
  refine turn_eq_zero _ _ ?_
  show max 0 (-1 : ℝ) / 8 ≤ |box (-1, 0, z)|
  rw [max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), zero_div]
  exact abs_nonneg _

theorem box_right (z : ℝ) : box (1, 0, z) = max (1 / 4) |z| - 1 := by
  show max (|(1 : ℝ)| / 4) (max (|(0 : ℝ)| / 2) |z|) - 1 = max (1 / 4) |z| - 1
  rw [abs_one, abs_zero, zero_div, max_eq_right (abs_nonneg z)]

/-- On the top, the left side and the bottom of the loop the angle around ring 2 is zero. -/
theorem g2_loop_zero {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 3 / 4) : g2 (loopX s, 0, loopZ s) = 0 := by
  rcases le_total s (1 / 4) with hA | hA
  · obtain ⟨hx, hz⟩ := loop_q1 h0 hA
    rw [hx, hz]
    exact g2_zero_far _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)
  · rcases le_total s (1 / 2) with hB | hB
    · obtain ⟨hx, hz⟩ := loop_q2 hA hB
      rw [hx, hz]
      exact g2_zero_left _
    · obtain ⟨hx, hz⟩ := loop_q3 hB h1
      rw [hx, hz]
      exact g2_zero_far _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)

/-- The real lift of the loop of angles `round (lift1 s) • g2 (loop3 s)`: it climbs from 0 to 1
while the loop passes up through the box surface below the flat rectangle of ring 1. -/
noncomputable def lift2 (s : ℝ) : ℝ := 1 - clamp (105 / 2 - 64 * s)

theorem continuous_lift2 : Continuous lift2 :=
  continuous_const.sub
    (continuous_clamp.comp (continuous_const.sub (continuous_const.mul continuous_id)))

theorem lift2_zero : lift2 0 = 0 := by
  unfold lift2
  rw [clamp_of_one_le (by norm_num)]
  norm_num

theorem lift2_one : lift2 1 = 1 := by
  unfold lift2
  rw [clamp_of_nonpos (by norm_num)]
  norm_num

theorem lift2_coe {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((lift2 s : ℝ) : Ang) = round (lift1 s) • g2 (loopX s, 0, loopZ s) := by
  rcases le_total s (3 / 4) with hA | hA
  · rw [g2_loop_zero h0 hA, smul_zero]
    unfold lift2
    rw [clamp_of_one_le (by linarith), sub_self]
    rfl
  · obtain ⟨hx, hz⟩ := loop_q4 hA h1
    rcases le_total s (27 / 32) with hB | hB
    · have hmax : max (1 / 4) |16 * s - 14| = 14 - 16 * s := by
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      have hg : g2 (loopX s, 0, loopZ s) = ((clamp (105 / 2 - 64 * s) : ℝ) : Ang) := by
        rw [hx, hz]
        show ((clamp ((box (1, 0, 16 * s - 14) + max 0 (1 : ℝ) / 8) /
          (2 * (max 0 (1 : ℝ) / 8))) : ℝ) : Ang) = _
        rw [box_right, hmax, max_eq_right (zero_le_one' ℝ)]
        congr 2
        ring
      rw [lift1_low hA hB, round_intCast, hg, neg_one_zsmul]
      unfold lift2
      rw [AddCircle.coe_sub, AddCircle.coe_period (1 : ℝ), zero_sub]
    · unfold lift2
      rw [clamp_of_nonpos (by linarith), sub_zero, AddCircle.coe_period (1 : ℝ)]
      rcases le_total s (29 / 32) with hC | hC
      · have hbox : box (1, 0, 16 * s - 14) ≤ -(1 / 2) := by
          rw [box_right]
          have hm : max (1 / 4) |16 * s - 14| ≤ 1 / 2 :=
            max_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
          linarith
        have hg : g2 (loopX s, 0, loopZ s) = 0 := by
          rw [hx, hz]
          refine turn_eq_zero _ _ ?_
          show max 0 (1 : ℝ) / 8 ≤ |box (1, 0, 16 * s - 14)|
          rw [abs_of_nonpos (by linarith), max_eq_right (zero_le_one' ℝ)]
          linarith
        rw [hg, smul_zero]
      · rw [lift1_high hC h1, round_zero, zero_smul]

/-! ## The loop around ring 3 cannot be contracted off rings 1 and 2 -/

theorem g2_corner : g2 corner = 0 :=
  g2_zero_far 1 2 (by norm_num) (by norm_num)

/-- **The loop around ring 3 cannot be contracted to a point in the complement of rings 1 and
2.** There is no continuous family of loops, all based at the corner and none touching ring 1 or
ring 2, that starts at the loop around ring 3 and ends at the constant loop. -/
theorem ring3_loop_not_contractible (F : C(I × I, Space))
    (F0 : ∀ s : I, F (0, s) = loop3 s) (F1 : ∀ s : I, F (1, s) = corner)
    (Fl : ∀ t : I, F (t, 0) = corner) (Fr : ∀ t : I, F (t, 1) = corner)
    (Fav : ∀ a, F a ∉ ring1 ∪ ring2) : False := by
  have h := lift_end_zero g1 g2 box ring1 ring2 continuous_box continuousAt_g1 continuousAt_g2
    g2_eq_zero_of_box_lt g1_eq_zero_of_box_ge loop3 corner g2_corner
    ⟨fun s : I => lift1 s, continuous_lift1.comp continuous_subtype_val⟩ (fun s => lift1_coe s)
    F F0 F1 Fl Fr Fav
    ⟨fun s : I => lift2 s, continuous_lift2.comp continuous_subtype_val⟩
    (fun s => lift2_coe s.2.1 s.2.2) lift2_zero
  have h1 : lift2 1 = 0 := h
  rw [lift2_one] at h1
  exact one_ne_zero h1

/-! ## Separating by a homeomorphism of space -/

/-- `A` and `B` can be separated: some homeomorphism of space carries them to opposite sides of
a plane (the plane where the linear form `ℓ` takes the value `c`). -/
def Separable (A B : Set Space) : Prop :=
  ∃ (h : Space ≃ₜ Space) (ℓ : Space →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ p ∈ A, ℓ (h p) < c) ∧ ∀ p ∈ B, c < ℓ (h p)

/-- A weighted mean of two numbers below `c` is below `c`. -/
theorem mean_lt {u v c t : ℝ} (hu : u < c) (hv : v < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * u + t * v < c := by
  rcases le_total t (1 / 2) with ht | ht
  · have e1 := mul_pos (by linarith : (0 : ℝ) < 1 - t) (sub_pos.mpr hu)
    have e2 := mul_nonneg h0 (sub_pos.mpr hv).le
    linarith
  · have e1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (sub_pos.mpr hu).le
    have e2 := mul_pos (by linarith : (0 : ℝ) < t) (sub_pos.mpr hv)
    linarith

/-- **Ring 3 cannot be separated from rings 1 and 2.** If a homeomorphism of space put ring 3
on one side of a plane and rings 1 and 2 on the other, the loop around ring 3 could be pulled
back along straight lines on its own side, which contracts it off rings 1 and 2. -/
theorem not_separable_ring3 : ¬ Separable ring3 (ring1 ∪ ring2) := by
  rintro ⟨h, ℓ, c, hA, hB⟩
  have hcont : Continuous fun a : I × I =>
      h.symm ((1 - (a.1 : ℝ)) • h (loop3 a.2) + (a.1 : ℝ) • h corner) :=
    h.symm.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (h.continuous.comp (loop3.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
  refine ring3_loop_not_contractible ⟨_, hcont⟩ (fun s => ?_) (fun s => ?_) (fun t => ?_)
    (fun t => ?_) (fun a ha => ?_)
  · show h.symm ((1 - ((0 : I) : ℝ)) • h (loop3 s) + ((0 : I) : ℝ) • h corner) = loop3 s
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, h.symm_apply_apply]
  · show h.symm ((1 - ((1 : I) : ℝ)) • h (loop3 s) + ((1 : I) : ℝ) • h corner) = corner
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, h.symm_apply_apply]
  · show h.symm ((1 - (t : ℝ)) • h (loop3 0) + (t : ℝ) • h corner) = corner
    rw [loop3_zero, ← add_smul, sub_add_cancel, one_smul, h.symm_apply_apply]
  · show h.symm ((1 - (t : ℝ)) • h (loop3 1) + (t : ℝ) • h corner) = corner
    rw [loop3_one, ← add_smul, sub_add_cancel, one_smul, h.symm_apply_apply]
  · have hlt : ℓ ((1 - (a.1 : ℝ)) • h (loop3 a.2) + (a.1 : ℝ) • h corner) < c := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact mean_lt (hA _ (loop3_mem a.2)) (hA _ (loop3_zero ▸ loop3_mem 0)) a.1.2.1 a.1.2.2
    have hgt : c < ℓ (h (h.symm ((1 - (a.1 : ℝ)) • h (loop3 a.2) + (a.1 : ℝ) • h corner))) :=
      hB _ ha
    rw [h.apply_symm_apply] at hgt
    exact lt_asymm hlt hgt

/-! ## Turning the axes -/

/-- Turning the axes: `(x, y, z)` goes to `(z, x, y)`. It carries ring 1 to ring 2, ring 2 to
ring 3 and ring 3 to ring 1. -/
def cyc : Space ≃ₜ Space where
  toFun := fun p => (p.2.2, p.1, p.2.1)
  invFun := fun p => (p.2.1, p.2.2, p.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)
  continuous_invFun := continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)

theorem cyc_ring1 (p : Space) (hp : p ∈ ring1) : cyc p ∈ ring2 := hp

theorem cyc_ring2 (p : Space) (hp : p ∈ ring2) : cyc p ∈ ring3 := hp

theorem cyc_ring3 (p : Space) (hp : p ∈ ring3) : cyc p ∈ ring1 := hp

/-- A separation can be carried back along the turn of the axes. -/
theorem separable_of_cyc (A B A' B' : Set Space) (hA : ∀ p ∈ A', cyc p ∈ A)
    (hB : ∀ p ∈ B', cyc p ∈ B) (hs : Separable A B) : Separable A' B' := by
  obtain ⟨h, ℓ, c, h1, h2⟩ := hs
  exact ⟨cyc.trans h, ℓ, c, fun p hp => h1 _ (hA p hp), fun p hp => h2 _ (hB p hp)⟩

/-- **Ring 1 cannot be separated from rings 2 and 3.** -/
theorem not_separable_ring1 : ¬ Separable ring1 (ring2 ∪ ring3) := fun hs =>
  not_separable_ring3 (separable_of_cyc ring1 (ring2 ∪ ring3) ring3 (ring1 ∪ ring2) cyc_ring3
    (fun p hp => hp.elim (fun h1 => Or.inl (cyc_ring1 p h1)) fun h2 => Or.inr (cyc_ring2 p h2))
    hs)

/-- **Ring 2 cannot be separated from rings 3 and 1.** -/
theorem not_separable_ring2 : ¬ Separable ring2 (ring3 ∪ ring1) := fun hs =>
  not_separable_ring1 (separable_of_cyc ring2 (ring3 ∪ ring1) ring1 (ring2 ∪ ring3) cyc_ring1
    (fun p hp => hp.elim (fun h2 => Or.inl (cyc_ring2 p h2)) fun h3 => Or.inr (cyc_ring3 p h3))
    hs)

/-- Separation does not depend on the order of the two sets. -/
theorem separable_comm (A B : Set Space) (hs : Separable A B) : Separable B A := by
  obtain ⟨h, ℓ, c, h1, h2⟩ := hs
  refine ⟨h, -ℓ, -c, fun p hp => ?_, fun p hp => ?_⟩
  · rw [LinearMap.neg_apply]
    exact neg_lt_neg (h2 p hp)
  · rw [LinearMap.neg_apply]
    exact neg_lt_neg (h1 p hp)

/-! ## Pulling a pair apart by an ambient isotopy -/

/-- `A` and `B` can be pulled apart: there is an ambient isotopy, a family `h t` of
homeomorphisms of space that starts at the identity and is continuous in `t` and the point
together (and so are the inverses), whose member `h 1` carries `A` and `B` to opposite sides of
a plane. -/
def PulledApart (A B : Set Space) : Prop :=
  ∃ h : ℝ → Space ≃ₜ Space,
    Continuous (fun a : ℝ × Space => h a.1 a.2) ∧
    Continuous (fun a : ℝ × Space => (h a.1).symm a.2) ∧
    (∀ p, h 0 p = p) ∧
    ∃ (ℓ : Space →ₗ[ℝ] ℝ) (c : ℝ), (∀ p ∈ A, ℓ (h 1 p) < c) ∧ ∀ p ∈ B, c < ℓ (h 1 p)

/-- What can be pulled apart can be separated. -/
theorem separable_of_pulledApart (A B : Set Space) (hp : PulledApart A B) : Separable A B := by
  obtain ⟨h, -, -, -, ℓ, c, hA, hB⟩ := hp
  exact ⟨h 1, ℓ, c, hA, hB⟩

/-- The profile of the slide, a function of `(y, z)`: it is `-3` on the shadow of ring 1 (the
stretch `|y| ≤ 1` of the line `z = 0`) and `3` on the shadow of ring 2. -/
noncomputable def profile (w : ℝ × ℝ) : ℝ := 3 - 6 * clamp (2 - 2 * max (|w.1| / 2) |w.2|)

theorem continuous_profile : Continuous profile :=
  continuous_const.sub (continuous_const.mul (continuous_clamp.comp (continuous_const.sub
    (continuous_const.mul ((continuous_fst.abs.div_const 2).max continuous_snd.abs)))))

/-- Sliding space along `x` by `t` times the profile of `(y, z)`. For every `t` this is a
homeomorphism of space: sliding back undoes it. -/
noncomputable def slide (t : ℝ) : Space ≃ₜ Space where
  toFun := fun p => (p.1 + t * profile p.2, p.2)
  invFun := fun p => (p.1 - t * profile p.2, p.2)
  left_inv := fun p => Prod.ext (add_sub_cancel_right p.1 (t * profile p.2)) rfl
  right_inv := fun p => Prod.ext (sub_add_cancel p.1 (t * profile p.2)) rfl
  continuous_toFun :=
    (continuous_fst.add (continuous_const.mul (continuous_profile.comp continuous_snd))).prodMk
      continuous_snd
  continuous_invFun :=
    (continuous_fst.sub (continuous_const.mul (continuous_profile.comp continuous_snd))).prodMk
      continuous_snd

theorem profile_ring1 (p : Space) (hp : p ∈ ring1) : profile p.2 = -3 := by
  have hz : p.2.2 = 0 := hp.1
  have hy : |p.2.1| ≤ 1 := (le_max_right (|p.1| / 2) |p.2.1|).trans hp.2.le
  unfold profile
  rw [hz, abs_zero, max_eq_left (by positivity : (0 : ℝ) ≤ |p.2.1| / 2),
    clamp_of_one_le (by linarith : 1 ≤ 2 - 2 * (|p.2.1| / 2))]
  norm_num

theorem profile_ring2 (p : Space) (hp : p ∈ ring2) : profile p.2 = 3 := by
  have hm : max (|p.2.1| / 2) |p.2.2| = 1 := hp.2
  unfold profile
  rw [hm, clamp_of_nonpos (by norm_num : (2 : ℝ) - 2 * 1 ≤ 0)]
  norm_num

/-- **Rings 1 and 2 can be pulled apart**: the slide along `x` carries ring 1 to `x ≤ -1` and
ring 2 to `x = 3`. -/
theorem pulledApart_12 : PulledApart ring1 ring2 := by
  refine ⟨slide, ?_, ?_, fun p => ?_, LinearMap.fst ℝ ℝ (ℝ × ℝ), 0, fun p hp => ?_,
    fun p hp => ?_⟩
  · exact (continuous_snd.fst.add
      (continuous_fst.mul (continuous_profile.comp continuous_snd.snd))).prodMk continuous_snd.snd
  · exact (continuous_snd.fst.sub
      (continuous_fst.mul (continuous_profile.comp continuous_snd.snd))).prodMk continuous_snd.snd
  · exact Prod.ext (by show p.1 + 0 * profile p.2 = p.1; rw [zero_mul, add_zero]) rfl
  · have hx : |p.1| / 2 ≤ 1 := (le_max_left (|p.1| / 2) |p.2.1|).trans hp.2.le
    show p.1 + 1 * profile p.2 < 0
    rw [profile_ring1 p hp]
    linarith [le_abs_self p.1]
  · have hx : p.1 = 0 := hp.1
    show 0 < p.1 + 1 * profile p.2
    rw [profile_ring2 p hp, hx]
    norm_num

/-- The turn of the axes as a linear map. -/
def cycL : Space →ₗ[ℝ] Space where
  toFun := fun p => (p.2.2, p.1, p.2.1)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- A pulling apart can be carried back along the turn of the axes. -/
theorem pulledApart_of_cyc (A B A' B' : Set Space) (hA : ∀ p ∈ A', cyc p ∈ A)
    (hB : ∀ p ∈ B', cyc p ∈ B) (hs : PulledApart A B) : PulledApart A' B' := by
  obtain ⟨h, hc, hci, h0, ℓ, c, h1, h2⟩ := hs
  refine ⟨fun t => (cyc.trans (h t)).trans cyc.symm, ?_, ?_, fun p => ?_, ℓ.comp cycL, c,
    fun p hp => ?_, fun p hp => ?_⟩
  · exact cyc.symm.continuous.comp
      (hc.comp (continuous_fst.prodMk (cyc.continuous.comp continuous_snd)))
  · exact cyc.symm.continuous.comp
      (hci.comp (continuous_fst.prodMk (cyc.continuous.comp continuous_snd)))
  · show cyc.symm (h 0 (cyc p)) = p
    rw [h0, cyc.symm_apply_apply]
  · exact h1 _ (hA p hp)
  · exact h2 _ (hB p hp)

/-- **Rings 3 and 1 can be pulled apart.** -/
theorem pulledApart_31 : PulledApart ring3 ring1 :=
  pulledApart_of_cyc ring1 ring2 ring3 ring1 cyc_ring3 cyc_ring1 pulledApart_12

/-- **Rings 2 and 3 can be pulled apart.** -/
theorem pulledApart_23 : PulledApart ring2 ring3 :=
  pulledApart_of_cyc ring3 ring1 ring2 ring3 cyc_ring2 cyc_ring3 pulledApart_31

/-! ## The rings are closed loops, and no two of them meet -/

/-- The unit circle in the plane. -/
abbrev Circ := {v : ℝ × ℝ // v.1 ^ 2 + v.2 ^ 2 = 1}

/-- `L` is a closed loop: the image of the unit circle under a continuous one-to-one map. -/
def IsLoop (L : Set Space) : Prop :=
  ∃ f : Circ → Space, Continuous f ∧ Function.Injective f ∧ Set.range f = L

theorem gauge_pos (v : Circ) : 0 < max |v.1.1| |v.1.2| := by
  by_contra hn
  have e1 : v.1.1 = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans (not_lt.mp hn))
  have e2 : v.1.2 = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans (not_lt.mp hn))
  have h := v.2
  rw [e1, e2] at h
  norm_num at h

/-- The unit circle laid onto ring 1 along the rays from the centre. -/
noncomputable def toRing1 (v : Circ) : Space :=
  (2 * v.1.1 / max |v.1.1| |v.1.2|, v.1.2 / max |v.1.1| |v.1.2|, 0)

theorem continuous_toRing1 : Continuous toRing1 := by
  have hN : Continuous fun v : Circ => max |v.1.1| |v.1.2| :=
    continuous_subtype_val.fst.abs.max continuous_subtype_val.snd.abs
  have hne : ∀ v : Circ, max |v.1.1| |v.1.2| ≠ 0 := fun v => (gauge_pos v).ne'
  exact ((continuous_const.mul continuous_subtype_val.fst).div hN hne).prodMk
    ((continuous_subtype_val.snd.div hN hne).prodMk continuous_const)

theorem toRing1_mem (v : Circ) : toRing1 v ∈ ring1 := by
  have hN := gauge_pos v
  refine ⟨rfl, ?_⟩
  show max (|2 * v.1.1 / (max |v.1.1| |v.1.2|)| / 2) |v.1.2 / (max |v.1.1| |v.1.2|)| = 1
  rw [abs_div (2 * v.1.1) (max |v.1.1| |v.1.2|), abs_div v.1.2 (max |v.1.1| |v.1.2|),
    abs_mul, abs_two, abs_of_pos hN,
    show 2 * |v.1.1| / max |v.1.1| |v.1.2| / 2 = |v.1.1| / max |v.1.1| |v.1.2| by ring,
    max_div_div_right hN.le, div_self hN.ne']

theorem toRing1_injective : Function.Injective toRing1 := by
  intro v w hvw
  have hNv := gauge_pos v
  have hNw := gauge_pos w
  have h1 : 2 * v.1.1 / max |v.1.1| |v.1.2| = 2 * w.1.1 / max |w.1.1| |w.1.2| :=
    congrArg Prod.fst hvw
  have h2 : v.1.2 / max |v.1.1| |v.1.2| = w.1.2 / max |w.1.1| |w.1.2| :=
    congrArg (fun p : Space => p.2.1) hvw
  rw [div_eq_div_iff hNv.ne' hNw.ne'] at h1 h2
  have e1 : v.1.1 * max |w.1.1| |w.1.2| = w.1.1 * max |v.1.1| |v.1.2| := by linarith
  have hsq : (max |w.1.1| |w.1.2|) ^ 2 = (max |v.1.1| |v.1.2|) ^ 2 :=
    calc (max |w.1.1| |w.1.2|) ^ 2
        = (v.1.1 ^ 2 + v.1.2 ^ 2) * (max |w.1.1| |w.1.2|) ^ 2 := by rw [v.2, one_mul]
      _ = (v.1.1 * max |w.1.1| |w.1.2|) ^ 2 + (v.1.2 * max |w.1.1| |w.1.2|) ^ 2 := by ring
      _ = (w.1.1 * max |v.1.1| |v.1.2|) ^ 2 + (w.1.2 * max |v.1.1| |v.1.2|) ^ 2 := by
        rw [e1, h2]
      _ = (w.1.1 ^ 2 + w.1.2 ^ 2) * (max |v.1.1| |v.1.2|) ^ 2 := by ring
      _ = (max |v.1.1| |v.1.2|) ^ 2 := by rw [w.2, one_mul]
  have hprod : (max |w.1.1| |w.1.2| - max |v.1.1| |v.1.2|) *
      (max |w.1.1| |w.1.2| + max |v.1.1| |v.1.2|) = 0 := by
    linear_combination hsq
  have hN : max |w.1.1| |w.1.2| = max |v.1.1| |v.1.2| := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (by linarith : max |w.1.1| |w.1.2| + max |v.1.1| |v.1.2| ≠ 0).elim
  rw [hN] at e1 h2
  exact Subtype.ext (Prod.ext (mul_right_cancel₀ hNv.ne' e1) (mul_right_cancel₀ hNv.ne' h2))

theorem toRing1_surj (p : Space) (hp : p ∈ ring1) : ∃ v : Circ, toRing1 v = p := by
  have hz : p.2.2 = 0 := hp.1
  have hm : max (|p.1| / 2) |p.2.1| = 1 := hp.2
  have hpos : 0 < (p.1 / 2) ^ 2 + p.2.1 ^ 2 := by
    rcases max_choice (|p.1| / 2) |p.2.1| with hc | hc
    · have e : |p.1| / 2 = 1 := hc.symm.trans hm
      rw [show (p.1 / 2) ^ 2 = (|p.1| / 2) ^ 2 by rw [div_pow, div_pow, sq_abs], e]
      positivity
    · have e : |p.2.1| = 1 := hc.symm.trans hm
      rw [← sq_abs p.2.1, e]
      positivity
  have hr : 0 < Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2) := Real.sqrt_pos.mpr hpos
  have hr2 : Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2) ^ 2 = (p.1 / 2) ^ 2 + p.2.1 ^ 2 :=
    Real.sq_sqrt hpos.le
  have hcirc : (p.1 / 2 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)) ^ 2 +
      (p.2.1 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)) ^ 2 = 1 := by
    rw [div_pow (p.1 / 2) _ 2, div_pow p.2.1 _ 2, ← add_div, hr2, div_self hpos.ne']
  have hgauge : max |p.1 / 2 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)|
      |p.2.1 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)| =
      1 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2) := by
    rw [abs_div (p.1 / 2) _, abs_div p.2.1 _, abs_of_pos hr, abs_div p.1 2, abs_two,
      max_div_div_right hr.le, hm]
  refine ⟨⟨(p.1 / 2 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2),
    p.2.1 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)), hcirc⟩, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ hz.symm)
  · show 2 * (p.1 / 2 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)) /
      max |p.1 / 2 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)|
        |p.2.1 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)| = p.1
    rw [hgauge, div_div_eq_mul_div, div_one, mul_assoc, div_mul_cancel₀ _ hr.ne']
    ring
  · show p.2.1 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2) /
      max |p.1 / 2 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)|
        |p.2.1 / Real.sqrt ((p.1 / 2) ^ 2 + p.2.1 ^ 2)| = p.2.1
    rw [hgauge, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hr.ne']

/-- **Ring 1 is a closed loop.** -/
theorem isLoop_ring1 : IsLoop ring1 :=
  ⟨toRing1, continuous_toRing1, toRing1_injective,
    Set.eq_of_subset_of_subset (fun _ ⟨v, hv⟩ => hv ▸ toRing1_mem v)
      fun p hp => toRing1_surj p hp⟩

/-- A closed loop turned with the axes is a closed loop. -/
theorem isLoop_of_cyc (L L' : Set Space) (hLL : ∀ p, p ∈ L' ↔ cyc.symm p ∈ L) (hL : IsLoop L) :
    IsLoop L' := by
  obtain ⟨f, hf, hinj, hrange⟩ := hL
  refine ⟨fun v => cyc (f v), cyc.continuous.comp hf, fun v w hvw => hinj (cyc.injective hvw),
    Set.ext fun p => ?_⟩
  rw [hLL p, ← hrange]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, by rw [← hv, cyc.symm_apply_apply]⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, by show cyc (f v) = p; rw [hv, cyc.apply_symm_apply]⟩

/-- **Ring 2 is a closed loop.** -/
theorem isLoop_ring2 : IsLoop ring2 :=
  isLoop_of_cyc ring1 ring2 (fun _ => Iff.rfl) isLoop_ring1

/-- **Ring 3 is a closed loop.** -/
theorem isLoop_ring3 : IsLoop ring3 :=
  isLoop_of_cyc ring2 ring3 (fun _ => Iff.rfl) isLoop_ring2

theorem rect_disjoint (a b c : ℝ) (h1 : rect a b c) (h2 : rect b c a) : False := by
  have hc : c = 0 := h1.1
  have hm1 : max (|a| / 2) |b| = 1 := h1.2
  have ha : a = 0 := h2.1
  have hm2 : max (|b| / 2) |c| = 1 := h2.2
  rw [ha, abs_zero, zero_div, max_eq_right (abs_nonneg b)] at hm1
  rw [hc, abs_zero, hm1, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm2
  norm_num at hm2

theorem disjoint_12 : Disjoint ring1 ring2 :=
  Set.disjoint_left.mpr fun p h1 h2 => rect_disjoint p.1 p.2.1 p.2.2 h1 h2

theorem disjoint_23 : Disjoint ring2 ring3 :=
  Set.disjoint_left.mpr fun p h1 h2 => rect_disjoint p.2.1 p.2.2 p.1 h1 h2

theorem disjoint_31 : Disjoint ring3 ring1 :=
  Set.disjoint_left.mpr fun p h1 h2 => rect_disjoint p.2.2 p.1 p.2.1 h1 h2

/-! ## The catalog statement -/

/-- **F-0089: three closed loops inseparably linked while every pair of them is unlinked.**

The three rings are closed loops, no two of them meet, every pair of them can be pulled apart by
an ambient isotopy to opposite sides of a plane, and no homeomorphism of space carries any one
of them and the other two to opposite sides of a plane. -/
theorem F0089 :
    (IsLoop ring1 ∧ IsLoop ring2 ∧ IsLoop ring3) ∧
    (Disjoint ring1 ring2 ∧ Disjoint ring2 ring3 ∧ Disjoint ring3 ring1) ∧
    (PulledApart ring1 ring2 ∧ PulledApart ring2 ring3 ∧ PulledApart ring3 ring1) ∧
    (¬ Separable ring1 (ring2 ∪ ring3) ∧ ¬ Separable ring2 (ring3 ∪ ring1) ∧
      ¬ Separable ring3 (ring1 ∪ ring2)) :=
  ⟨⟨isLoop_ring1, isLoop_ring2, isLoop_ring3⟩, ⟨disjoint_12, disjoint_23, disjoint_31⟩,
    ⟨pulledApart_12, pulledApart_23, pulledApart_31⟩,
    ⟨not_separable_ring1, not_separable_ring2, not_separable_ring3⟩⟩

/-- The catalog statement in its plain form: there are three closed loops in space, no two of
them meeting, such that every pair can be pulled apart and no one of them can be separated from
the other two. -/
theorem three_loops :
    ∃ L1 L2 L3 : Set Space,
      (IsLoop L1 ∧ IsLoop L2 ∧ IsLoop L3) ∧
      (Disjoint L1 L2 ∧ Disjoint L2 L3 ∧ Disjoint L3 L1) ∧
      (PulledApart L1 L2 ∧ PulledApart L2 L3 ∧ PulledApart L3 L1) ∧
      (¬ Separable L1 (L2 ∪ L3) ∧ ¬ Separable L2 (L3 ∪ L1) ∧ ¬ Separable L3 (L1 ∪ L2)) :=
  ⟨ring1, ring2, ring3, F0089⟩

end W44_F0089

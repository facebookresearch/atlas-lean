/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Overlay
public import CSLibExt.Complexity.NPComplete.OrientalHouse.InkTransfer
import Mathlib.Tactic.FinCases

/-!
# White ink on the rotated cores

The steps internal to a core determine the turns into and out of each seed.
The margin of the core keeps even neighboring seed cells in the same core.
The half turn at the first signal puts the cut on the prescribed edge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open Tile Block Net

namespace RotatedInk
variable (P : Plan) (bond : Point → Point → Prop)

/-- Place a white core corner in the rotated rectangle. -/
noncomputable def lift (h : P.drawing.Hub)
    (x : (Core.sewing (P.span h) (P.slit h)).White × Fin 4) : (P.mat bond).White × Fin 4 :=
  (⟨P.atBlock h x.1.val, (P.white_at x.1.property.1).mpr x.1.property⟩, P.angle h + x.2)

/-- All internal steps survive except the outgoing ports. -/
def Preserves := ∀ h x, (∀ j, x ≠ Core.port (P.span_bounds h).2 (P.slit h) j) →
  (P.mat bond).seams.contour (lift P bond h x) =
    lift P bond h ((Core.sewing (P.span h) (P.slit h)).seams.contour x)

/-- Global pre-seed corners are exactly the placed local ones. -/
def early (pre : ∀ w t, (Core.sewing w t).White × Fin 4 → Prop) (x : (P.mat bond).White × Fin 4) :=
  ∃ h y, pre (P.span h) (P.slit h) y ∧ lift P bond h y = x

/-- The seed at a named switch contact. -/
noncomputable def seed (a : P.Arm × Track) (k : Fin 8) : (P.mat bond).White × Fin 4 :=
  let j := P.numbering.symm a
  lift P bond j.1 (Core.seedCorner (P.span_bounds j.1).2 (P.slit j.1) j.2 k)

/-- Direction of a seed in the rotated tile. -/
noncomputable def dir (a : P.Arm × Track) := P.angle (P.numbering.symm a).1 + 3

/-- Readout at seeds, cut and ordinary cells. -/
def Reads (pre : ∀ w t, (Core.sewing w t).White × Fin 4 → Prop) (U : Point → ℕ × ℕ) :=
  letI := Classical.propDecidable
  let S := P.mat bond
  let marked := Set.range (P.mark bond)
  let into := fun x => if x ∈ marked then x.2 + 2 else S.arrow x
  let out := fun x => if x ∈ marked then x.2 else S.arrow x
  (∀ a k, U (S.atCorner (seed P bond a k)) = (Paint.seed (dir P a) k).encode (0, 0)) ∧
  U (corner Stamp.cutBlock 0) = (3, 0) ∧ U (corner Stamp.cutBlock 1) = (2, code 2) ∧
  ∀ x, S.atCorner x ≠ corner Stamp.cutBlock 0 → S.atCorner x ≠ corner Stamp.cutBlock 1 →
    (∀ a k, x ≠ seed P bond a k) →
    ((U (S.atCorner x)).1 % 8, (U (S.atCorner x)).2) =
      if early P bond pre x then (0, code (into (S.seams.contour.symm x))) else (1, code (out x))

section
open Core
variable {P : Plan} {bond : Point → Point → Prop} {h g : P.drawing.Hub}

private theorem same {x : (sewing (P.span h) (P.slit h)).White × Fin 4}
    {y : (sewing (P.span g) (P.slit g)).White × Fin 4} (e : lift P bond h x = lift P bond g y) :
    h = g ∧ x.1.val = y.1.val ∧ x.2 = y.2 := by
  have eq : P.atBlock h x.1.val = P.atBlock g y.1.val :=
    congrArg (fun z : (P.mat bond).White × Fin 4 => z.1.val) e
  have a := P.disjoint x.1.property.1 y.1.property.1 eq
  subst g
  exact ⟨rfl, P.at_inj h eq, add_left_cancel (a := P.angle h) (congrArg Prod.snd e)⟩

private theorem unmarked {x : (sewing (P.span h) (P.slit h)).White × Fin 4}
    (free : ∀ j, x ≠ Core.mark (P.span_bounds h).2 (P.slit h) j) :
    lift P bond h x ∉ Set.range (P.mark bond) := by
  rintro ⟨a, e⟩
  obtain ⟨⟨g, j⟩, rfl⟩ := P.numbering.surjective a
  rw [P.mark_slot] at e
  change lift P bond g (Core.mark (P.span_bounds g).2 (P.slit g) j) = _ at e
  obtain ⟨rfl, p, d⟩ := same e.symm
  exact free j (Prod.ext (Subtype.ext p) d)

private theorem above {x : (sewing (P.span h) (P.slit h)).White × Fin 4}
    (row : x.1.val.2 < -1) : lift P bond h x ∉ Set.range (P.mark bond) := by
  apply unmarked
  intro j e
  rw [e] at row
  change (track j 1).2 < -1 at row
  rw [(ends (P.span_bounds h).2 j).2.1] at row
  split at row <;> simp at row

-- Read directions from the endpoints of a preserved step, without assuming
-- that the two sewings agree on any other bond.
private theorem internal (steps : Preserves P bond) (h)
    (x : (sewing (P.span h) (P.slit h)).White × Fin 4) (row : x.1.val.2 ≠ -29) :
    let S := sewing (P.span h) (P.slit h)
    (P.mat bond).seams.contour (lift P bond h x) = lift P bond h (S.seams.contour x) ∧
    (P.mat bond).arrow (lift P bond h x) = P.angle h + S.arrow x := by
  intro S
  have eq := steps h x (by
    intro j e
    apply row
    rw [e]
    exact congrArg Prod.snd (ends (P.span_bounds h).2 j).2.2)
  have loc (y : S.White × Fin 4) : (P.mat bond).atCorner (lift P bond h y) =
      place (P.baseBlock h) (P.angle h) (S.atCorner y) :=
    (Block.tile _ _ _ _).symm
  refine ⟨eq, ?_⟩
  have a := (P.mat bond).next_corner (lift P bond h x)
  rw [eq, loc, loc, S.next_corner, Block.step] at a
  exact (show Function.Injective delta by unfold Function.Injective; decide)
    (add_left_cancel a.symm)

private theorem seed_block {w : ℕ} (hi : w ≤ 6) (t : Bool) (j : Fin (2 * w)) (k : Fin 8) :
    let p := (seedCorner hi t j k).1.val
    p.1 = outlet j - 1 ∧ (p.2 = -20 ∨ p.2 = -21) := by
  fin_cases k <;> first | exact ⟨rfl, .inl rfl⟩ | exact ⟨rfl, .inr rfl⟩

private theorem footprint (h) (j : Fin (2 * P.span h)) (k : Fin 8) :
    (P.mat bond).atCorner (lift P bond h (seedCorner (P.span_bounds h).2 (P.slit h) j k)) =
      place (P.atBlock h (outlet j - 1, -20)) (P.angle h + 3) (spot k) := by
  have compose (o p q : Point) (d : Fin 4) :
      place o d (place p 3 q) = place (o + spin d p) (d + 3) q := by
    fin_cases d <;> norm_num [place, corner, spin, Prod.ext_iff] <;> omega
  refine (Block.tile (P.baseBlock h) (P.angle h) _ _).symm.trans ?_
  rw [← Sewing.atCorner, seed_position]
  exact compose _ _ _ _

-- A one-block neighborhood of a seed still lies inside its core. Invert the
-- rotation there before using disjointness of the placed rectangles.
private theorem adjacent_slots (j : Fin (2 * P.span h)) (k : Fin 8)
    (i : Fin (2 * P.span g)) (l : Fin 8)
    (near : Neighbor
      ((P.mat bond).atCorner (lift P bond h (seedCorner (P.span_bounds h).2 (P.slit h) j k)))
      ((P.mat bond).atCorner (lift P bond g (seedCorner (P.span_bounds g).2 (P.slit g) i l)))) :
    P.numbering ⟨h, j⟩ = P.numbering ⟨g, i⟩ := by
  have invert (o p q : Point) (d e f : Fin 4)
      (hn : Neighbor (corner (o + spin d p) e) (corner q f)) :
      ∃ r : Point, o + spin d r = q ∧ p.1 - 1 ≤ r.1 ∧ r.1 ≤ p.1 + 1 ∧
        p.2 - 1 ≤ r.2 ∧ r.2 ≤ p.2 + 1 := by
    let b := o + spin d p
    have close : b.1 - 1 ≤ q.1 ∧ q.1 ≤ b.1 + 1 ∧ b.2 - 1 ≤ q.2 ∧ q.2 ≤ b.2 + 1 := by
      change Neighbor (corner b e) (corner q f) at hn
      fin_cases e <;> fin_cases f <;> simp [Neighbor, corner] at hn <;> omega
    refine ⟨spin (-d) (q - o), ?_⟩
    fin_cases d <;> simp [b, spin, Prod.ext_iff] at close ⊢ <;> omega
  let x := seedCorner (P.span_bounds h).2 (P.slit h) j k
  let y := seedCorner (P.span_bounds g).2 (P.slit g) i l
  obtain ⟨r, eq, bounds⟩ := invert (P.baseBlock h) x.1.val (P.atBlock g y.1.val) (P.angle h)
    (P.angle h + x.2) (P.angle g + y.2) near
  have hx : x.1.val.1 = outlet j - 1 ∧ (x.1.val.2 = -20 ∨ x.1.val.2 = -21) := seed_block _ _ _ _
  have inside : Inside (P.span h) r := by
    have range : -5 * (P.span h : ℤ) ≤ outlet j ∧ outlet j ≤ 5 * (P.span h : ℤ) + 2 := by
      unfold outlet
      split <;> omega
    unfold Inside
    omega
  have a := P.disjoint inside y.1.property.1 eq
  subst g
  have hy : y.1.val.1 = outlet i - 1 := (seed_block _ _ _ _).1
  have pr := congrArg Prod.fst (P.at_inj h eq)
  rcases lt_trichotomy j i with lt | rfl | gt
  · have := spaced lt; omega
  · rfl
  · have := spaced gt; omega

-- The west turn into the seed and the east turn out meet the same trunk.
-- On either side of this detour the vertical track points north.
private theorem trunk_turns {w : ℕ} (hi : w ≤ 6) (t : Bool) (j : Fin (2 * w)) :
    let S := sewing w t
    let a := seedCorner hi t j
    ∃ x y z : S.White × Fin 4, x.1.val.2 = -20 ∧ y.1.val.2 = -19 ∧ z.1.val.2 = -20 ∧
      S.seams.contour x = a 4 ∧ S.seams.contour y = x ∧ S.seams.contour (a 5) = z ∧
      S.arrow x = 3 ∧ S.arrow y = 0 ∧ S.arrow (a 5) = 1 ∧ S.arrow z = 0 := by
  intro S a
  have lo : 1 ≤ w := by have := j.isLt; omega
  have vertical (r : ℤ) (hr : -20 ≤ r) (hr' : r ≤ -19) :
      Parent w t (outlet j, r) (outlet j, r - 1) := by
    obtain ⟨u, _, p⟩ := trunk hi j (y := r) (by omega) (by omega)
    obtain ⟨_, v, q⟩ := trunk hi j (y := r - 1) (by omega) (by omega)
    rw [← p, ← q, show length j - (29 + (r - 1)) = length j - (29 + r) + 1 by omega]
    exact .path _ _ u (by omega)
  have low := vertical (-19) (by decide) le_rfl
  have high := vertical (-20) le_rfl (by decide)
  let b : S.White := ⟨(outlet j, -20), (parent_step lo hi high).1⟩
  let u : S.White := ⟨(outlet j, -19), (parent_step lo hi low).1⟩
  have sp : Spur j t (outlet j - 1, -20) := ⟨rfl, .inl rfl⟩
  let l := leaf sp hi
  have east : S.Used l 1 := (leaf_used hi sp 1).mpr (by simp)
  have eq : S.other l 1 east = b := by
    apply Subtype.ext
    simp [Sewing.other, l, leaf, b, delta]
  have west : S.Used b 3 := eq ▸ S.facing l 1 east
  have next (p : Point) : p + delta 0 = (p.1, p.2 - 1) := by
    simp [delta, Prod.ext_iff, sub_eq_add_neg]
  have north : S.Used u 0 := by
    simp only [Sewing.Used, next]
    exact ⟨b.property, .inl low⟩
  have up : S.Used b 0 := by
    simp only [Sewing.Used, next]
    exact ⟨(parent_step lo hi high).2.1, .inl high⟩
  have cross := S.cross east
  rw [eq] at cross
  have back : S.exchange (b, 3) = (l, 1) := by
    change S.exchange (b, (1 : Fin 4) + 2) = _
    rw [← cross, S.invol]
  refine ⟨(b, 3), (u, 0), (b, 0), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((S.exchange (b, 3)).1, finRotate 4 (S.exchange (b, 3)).2) = _
    rw [back]; rfl
  · change ((S.exchange (u, 0)).1, finRotate 4 (S.exchange (u, 0)).2) = _
    rw [S.cross north]
    exact Prod.ext (Subtype.ext (next u.val)) rfl
  · change ((S.exchange (l, 1)).1, finRotate 4 (S.exchange (l, 1)).2) = _
    rw [cross]; rfl
  · exact ite_eq_left west
  · exact ite_eq_left north
  · exact ite_eq_left east
  · exact ite_eq_left up

private theorem first_hub (P : Plan) : ∃ h, P.angle h = 2 ∧ P.slit h = true ∧ P.span h = 2 ∧
    P.atBlock h (-11, -25) = Stamp.cutBlock := by
  let v : P.drawing.Station false :=
    ⟨dilate (64, 0), P.firstPort, P.first_spec.1, P.first_spec.2.2.1⟩
  let h : P.drawing.Hub := .inl v
  have template : P.drawing.template (P.drawing.rep v) = ⟨.north, 2⟩ := by
    rw [← P.cut_template, Drawing.template, Drawing.template, (P.drawing.rep_spec v).1,
      P.first_spec.1]
  have angle : P.angle h = 2 := congrArg Template.turn template
  have wheel : P.drawing.wheel h = ⟨(0, 210), 2⟩ := by
    change wheelAt (P.drawing.template (P.drawing.rep v)).shape none = _
    rw [template]; rfl
  have site : (P.station h).val = dilate (64, 0) := rfl
  refine ⟨h, angle, ?_, ?_, ?_⟩
  · rw [Plan.slit, site, wheel, decide_eq_true rfl]; rfl
  · rw [Plan.span, ← P.drawing.width, wheel]
  · rw [P.rotate_add, angle, wheel, site]; rfl

private theorem turn_at_seed (steps : Preserves P bond) (h) (j : Fin (2 * P.span h)) :
    let S := P.mat bond
    let c := S.seams.contour
    let a := fun k => lift P bond h (seedCorner (P.span_bounds h).2 (P.slit h) j k)
    let x := c.symm (a 4)
    let y := c.symm x
    let z := c (a 5)
    x ∉ Set.range (P.mark bond) ∧ S.arrow x = P.angle h + 3 ∧
      y ∉ Set.range (P.mark bond) ∧ S.arrow y = P.angle h ∧
      S.arrow (a 5) = P.angle h + 1 ∧ z ∉ Set.range (P.mark bond) ∧ S.arrow z = P.angle h := by
  intro S c a
  obtain ⟨x, y, z, rx, ry, rz, cx, cy, cz, ax, ay, ac, az⟩ :=
    trunk_turns (P.span_bounds h).2 (P.slit h) j
  obtain ⟨ex, dx⟩ := internal steps h x (by omega)
  obtain ⟨ey, dy⟩ := internal steps h y (by omega)
  obtain ⟨ez, dc⟩ := internal steps h (seedCorner (P.span_bounds h).2 (P.slit h) j 5)
    (by change (-20 : ℤ) ≠ -29; decide)
  have dz := (internal steps h z (by omega)).2
  rw [cx] at ex
  rw [cy] at ey
  rw [cz] at ez
  have prev : c.symm (a 4) = lift P bond h x := c.symm_apply_eq.mpr ex.symm
  have back : c.symm (lift P bond h x) = lift P bond h y := c.symm_apply_eq.mpr ey.symm
  have next : c (a 5) = lift P bond h z := ez
  dsimp only
  rw [prev, back, next, dx, dy, dz, dc, ax, ay, az, ac, add_zero]
  exact ⟨above (by omega), rfl, above (by omega), rfl, rfl, above (by omega), rfl⟩

end

open scoped Classical in
/-- Given the local pre-seed rule, preservation of non-port contour steps and
`Reads` for the board labels, the prescribed cut has an unmarked source, the
specified endpoints and the white ink required for routing. -/
theorem transfer (pre) (hp : InkTransfer.PreRule pre) (U) (steps : Preserves P bond)
    (read : Reads P bond pre U) :
    ∃ z, (∀ j, z ≠ P.mark bond j) ∧ (P.mat bond).atCorner z = corner Stamp.cutBlock 0 ∧
      (P.mat bond).atCorner ((P.mat bond).seams.contour z) = corner Stamp.cutBlock 1 ∧
      InkTransfer.WhiteInk (P.mat bond) (P.mark bond) z U := by
  obtain ⟨g, angle, slit, width, pos⟩ := first_hub P
  let j : Fin (2 * P.span g) := ⟨0, by omega⟩
  let T := Core.sewing (P.span g) (P.slit g)
  have leaf : ∃ b : T.White, b.val = (Core.outlet j - 1, -25) ∧
      T.seams.contour (b, 2) = (b, 3) ∧ T.seams.contour (b, 3) = (b, 0) ∧
      T.arrow (b, 3) = 0 ∧ T.arrow (b, 0) = 1 := by
    unfold T
    rw [slit]
    have sp : Core.Spur j true (Core.outlet j - 1, -25) := ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
    have hi := (P.span_bounds g).2
    obtain ⟨a, b, -⟩ := Core.cut_steps hi (s := j) rfl
    refine ⟨Core.leaf sp hi, rfl, a, b, ?_, ?_⟩ <;>
      norm_num [Sewing.arrow, Core.leaf_used hi sp]
  obtain ⟨b, loc, e₂, e₃, a₃, a₀⟩ := leaf
  have row : b.val.2 = -25 := congrArg Prod.snd loc
  have spur : Core.Spur j (P.slit g) b.val := by
    rw [loc]
    exact ⟨rfl, .inr (.inr ⟨slit, rfl, rfl⟩)⟩
  have site : P.atBlock g b.val = Stamp.cutBlock := by
    have left : Core.outlet j = -10 := by
      unfold Core.outlet
      simp only [j, width]
      norm_num
    rw [loc, left]
    exact pos
  let S := P.mat bond
  let c := S.seams.contour
  let cut (d : Fin 4) := lift P bond g (b, d)
  have xy (d) : S.atCorner (cut d) = corner Stamp.cutBlock (2 + d) := by
    change corner (P.atBlock g b.val) (P.angle g + d) = _
    rw [site, angle]
  have free (d) : cut d ∉ Set.range (P.mark bond) := above (by change b.val.2 < -1; omega)
  have edge (d) := internal steps g (b, d) (by change b.val.2 ≠ -29; omega)
  have first : c (cut 2) = cut 3 := (edge 2).1.trans (congrArg (lift P bond g) e₂)
  have next : c (cut 3) = cut 0 := (edge 3).1.trans (congrArg (lift P bond g) e₃)
  have south : S.arrow (cut 3) = 2 := (edge 3).2.trans (by rw [angle, a₃]; rfl)
  have west : S.arrow (cut 0) = 3 := (edge 0).2.trans (by rw [angle, a₀]; rfl)
  have finish : S.atCorner (cut 2) = corner Stamp.cutBlock 0 := xy 2
  have start : S.atCorner (c (cut 2)) = corner Stamp.cutBlock 1 := by rw [first]; exact xy 3
  refine ⟨cut 2, fun i e => free 2 ⟨i, e.symm⟩, finish, start, ?_⟩
  obtain ⟨paint, lastInk, firstInk, plain⟩ := read
  let origin (a : P.Arm × Track) :=
    let i := P.numbering.symm a
    P.atBlock i.1 (Core.outlet i.2 - 1, -20)
  have slot (h) (i : Fin (2 * P.span h)) (k) : seed P bond (P.numbering ⟨h, i⟩) k =
      lift P bond h (Core.seedCorner (P.span_bounds h).2 (P.slit h) i k) := by
    let f (z : Σ u, Fin (2 * P.span u)) :=
      lift P bond z.1 (Core.seedCorner (P.span_bounds z.1).2 (P.slit z.1) z.2 k)
    change f (P.numbering.symm (P.numbering ⟨h, i⟩)) = f ⟨h, i⟩
    rw [Equiv.symm_apply_apply]
  have rule (h) := hp _ (P.span_bounds h).1 (P.span_bounds h).2 (P.slit h)
  unfold InkTransfer.WhiteInk
  dsimp only
  refine ⟨early P bond pre, seed P bond, origin, dir P, ?_, ?_, ?_, ?_, ?_, ?_, free 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨⟨h, i⟩, rfl⟩ := P.numbering.surjective a
    rw [P.mark_slot]
    let x := Core.mark (P.span_bounds h).2 (P.slit h) i
    have r : x.1.val.2 ≠ -29 := by
      change (Core.track i 1).2 ≠ -29
      rw [(Core.ends (P.span_bounds h).2 i).2.1]
      split <;> simp
    exact ⟨h, _, (rule h).1 i, (internal steps h x r).1.symm⟩
  · rintro _ ⟨h, x, hx, rfl⟩
    obtain ⟨away, advance⟩ := (rule h).2 x hx
    have clear {u} {y : (Core.sewing (P.span u) (P.slit u)).White × Fin 4}
        {i : Fin (2 * P.span u)} (sp : Core.Spur i (P.slit u) y.1.val) :
        lift P bond h x ≠ lift P bond u y := by
      intro e
      obtain ⟨rfl, p, -⟩ := same e
      exact (away i).2.2 (p.symm ▸ sp)
    rw [first, steps h x (fun i => (away i).2.1)]
    refine ⟨unmarked (fun i => (away i).1), clear spur, clear spur, ?_, ?_⟩
    · intro a k
      obtain ⟨⟨u, i⟩, rfl⟩ := P.numbering.surjective a
      rw [slot]
      apply clear (i := i)
      obtain ⟨col, r⟩ := seed_block (P.span_bounds u).2 (P.slit u) i k
      exact ⟨col, r.imp_right Or.inl⟩
    · rcases advance with more | ⟨i, endAt⟩
      · exact .inl ⟨h, _, more, rfl⟩
      exact .inr ⟨P.numbering ⟨h, i⟩, by rw [endAt, slot]⟩
  · intro a k
    rw [first]
    refine ⟨footprint (P := P) (bond := bond) (P.numbering.symm a).1 (P.numbering.symm a).2 k,
      ?_, ?_, ?_, paint a k⟩
    all_goals
      obtain ⟨⟨h, i⟩, rfl⟩ := P.numbering.surjective a
      rw [slot]
      have r := (seed_block (P.span_bounds h).2 (P.slit h) i k).2
    · exact above (by omega)
    all_goals
      intro eq
      have p := congrArg Prod.snd (same eq).2.1
      change _ = b.val.2 at p
      omega
  · intro a k t l near
    obtain ⟨⟨h, i⟩, rfl⟩ := P.numbering.surjective a
    obtain ⟨⟨u, m⟩, rfl⟩ := P.numbering.surjective t
    rw [slot, slot] at near
    exact adjacent_slots i k m l near
  · intro a k
    obtain ⟨⟨h, i⟩, rfl⟩ := P.numbering.surjective a
    rw [slot, slot]
    have r := (seed_block (P.span_bounds h).2 (P.slit h) i (Core.walk k.castSucc)).2
    rw [(internal steps h _ (by omega)).1, Core.seed_steps]
  · intro a
    obtain ⟨⟨h, i⟩, rfl⟩ := P.numbering.surjective a
    simp only [slot, dir, Equiv.symm_apply_apply]
    obtain ⟨fx, dx, fy, dy, ds, fz, dz⟩ := turn_at_seed steps h i
    rw [ite_eq_right fy, ite_eq_right fz, dy, ds, dz]
    exact ⟨fx, dx, (by decide : ∀ d : Fin 4, d ≠ d + 3 ∧ d + 1 = d + 3 + 2 ∧
      d ≠ d + 3 + 2) (P.angle h)⟩
  · rw [first]
    exact free 3
  · rw [first]
    intro eq
    have d := (same eq).2.2
    exact (by decide : (2 : Fin 4) ≠ 3) d
  · rw [first, next, ite_eq_right (free 0), south, west]
    decide
  · rw [finish, lastInk]
  · rw [start, first, south, firstInk]
  · intro x a d rest
    exact plain x (fun e => a (S.injective (e.trans finish.symm)))
      (fun e => d (S.injective (e.trans start.symm))) rest

end RotatedInk

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse

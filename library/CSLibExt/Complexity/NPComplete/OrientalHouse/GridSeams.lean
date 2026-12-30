/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Ends
import Mathlib.Tactic.FinCases

/-!
# Opening the named sides

The matching uses the original bonds inside each fragment and all pairs
of distinct mates. The remaining bonds attach blank tiles. Only a pair
of facing sides can be added, so this matching is realized by bonds
between neighboring blocks in the grid.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Block Connectors

variable (P : Plan)

abbrev Paper := {p // P.white p}
abbrev Corner := P.Paper × Fin 4
abbrev emptyBond (_ _ : Point) := False
noncomputable def closedMap : Seams P.Paper := (P.parts emptyBond).closed
noncomputable def jackSide : P.Jack → P.Corner := P.stub emptyBond
noncomputable def mate : P.Jack → P.Jack := PortWalk.mate (len P)

/-- A geometric pairing of opposite sides of a common grid edge. -/
def Across (x y : P.Corner) := y.1.val = x.1.val + delta x.2 ∧ y.2 = x.2 + 2

private theorem reverse (p : Point) (d : Fin 4) : p + delta d + delta (d + 2) = p := by
  fin_cases d <;> simp [delta, Prod.ext_iff]

theorem opposite {x y} (e : P.Across x y) : P.Across y x := by
  unfold Across at *
  rw [e.1, e.2, reverse]
  exact ⟨rfl, (by decide : ∀ d : Fin 4, d = d + 2 + 2) x.2⟩

theorem facing_internal (x : P.Corner) (e : P.closedMap.across x ≠ x) :
    P.Across x (P.closedMap.across x) := by
  let D := P.parts emptyBond
  change D.across x ≠ x at e
  change P.Across x (D.across x)
  revert e
  refine D.cases (fun x => D.across x ≠ x → P.Across x (D.across x)) ?_ ?_ x
  · rintro i ⟨b, d⟩
    rw [D.lift_eq]
    intro ne
    by_cases h : (D.piece i).Used b d
    · rw [Sewing.cross _ h]
      exact ⟨P.rotated emptyBond i b d h, (add_assoc _ _ _).symm⟩
    exact (ne (congrArg (D.corner i) ((D.piece i).fixed h))).elim
  intro y off ne
  exact (ne (by rw [Fragments.across, dite_eq_right off])).elim

private theorem bridge (a) : P.Across (P.jackSide (.outlet a)) (P.jackSide (.mouth a)) := by
  obtain ⟨⟨h, j⟩, rfl⟩ := P.numbering.surjective a
  let s := P.numbering ⟨h, j⟩
  change (P.side emptyBond (.mouth s)).1 = (P.side emptyBond (.outlet s)).1 +
    delta (P.side emptyBond (.outlet s)).2 ∧
    (P.side emptyBond (.mouth s)).2 = (P.side emptyBond (.outlet s)).2 + 2
  unfold s
  rw [P.mouth_stub, P.outlet_stub]
  refine ⟨?_, rfl⟩
  change P.atBlock h (Core.outlet j, -30) = P.atBlock h (Core.outlet j, -29) + delta (P.angle h)
  rw [P.rotate_add, P.rotate_add, ← add_zero (P.angle h)]
  simpa only [add_zero] using (show put (P.station h).val (P.angle h)
    ((P.drawing.wheel h).origin + (Core.outlet j, -30)) =
      put (P.station h).val (P.angle h) ((P.drawing.wheel h).origin + (Core.outlet j, -29)) +
        delta (P.angle h + 0) by
      rw [← Tile.step, add_assoc]
      simp [delta])

private theorem seam (a k i) :
    P.Across (P.jackSide (.jack a k i false)) (P.jackSide (.jack a k i true)) := by
  let x := P.side emptyBond (.jack a k i false)
  let y := P.side emptyBond (.jack a k i true)
  change y.1 = x.1 + delta x.2 ∧ y.2 = x.2 + 2
  unfold x y
  rw [P.jack, P.jack]
  refine ⟨?_, rfl⟩
  change put (tile P a (i.val + 1)) 0 (rimBlock (dir P a + 2) (PortTags.coord k)) =
    put (tile P a i.val) 0 (rimBlock (dir P a) (-PortTags.coord k)) + delta (dir P a)
  rw [(geometry P a).2.2.2.2.1 _ i.isLt, match_rim, neg_neg]

theorem face_mate (k) (e : P.mate k ≠ k) : P.Across (P.jackSide k) (P.jackSide (P.mate k)) := by
  rcases k with j | j | j | ⟨a, k, i, (_ | _)⟩
  · exact (e rfl).elim
  · exact P.bridge j
  · exact P.opposite (P.bridge j)
  · exact P.seam a k i
  · exact P.opposite (P.seam a k i)

theorem mate_twice (k) : P.mate (P.mate k) = k := by
  rcases k with j | j | j | ⟨a, k, i, (_ | _)⟩ <;> rfl

/-- Old internal sides together with the named seams. -/
def OpenSide (x : P.Corner) := P.closedMap.across x ≠ x ∨ ∃ k, x = P.jackSide k ∧ P.mate k ≠ k

theorem partner (x) (h : P.OpenSide x) : ∃ y, P.Across x y ∧ P.OpenSide y := by
  rcases h with e | ⟨k, rfl, ne⟩
  · exact ⟨_, P.facing_internal x e, .inl (P.closedMap.invol.injective.ne e)⟩
  exact ⟨_, P.face_mate k ne, .inr ⟨_, rfl, by rw [P.mate_twice]; exact ne.symm⟩⟩

theorem live_side (x) (h : P.OpenSide x) : index x.1.val ∈ Set.range P.tileOf := by
  apply (P.active emptyBond x.1).mp
  rcases h with e | ⟨k, rfl, -⟩
  · by_contra off
    apply e
    exact (show ∀ y : (P.mat emptyBond).White × Fin 4,
      ¬(P.parts emptyBond).active y.1 → (P.parts emptyBond).across y = y from by
        intro y hy
        rw [Fragments.across, dite_eq_right hy]) x off
  obtain ⟨⟨i, t⟩, rfl⟩ := P.key_bijective.2 k
  rw [jackSide, stub_key]
  exact ⟨i, (P.localStop i t).1, rfl⟩

/-- The blank edges are symmetric and never join two active tiles. -/
def GraftRule (edge : Point → Fin 4 → Prop) := ∀ p d, edge p d → P.white p ∧
  P.white (p + delta d) ∧ edge (p + delta d) (d + 2) ∧
  (index p ∈ Set.range P.tileOf → index (p + delta d) ∉ Set.range P.tileOf)

variable (edge : Point → Fin 4 → Prop)

/-- The final drawing, as a bond relation in the grid. -/
def full (p q : Point) := ∃ d, q = p + delta d ∧
  ((∃ h : P.white p, P.OpenSide (⟨p, h⟩, d)) ∨ edge p d)

private theorem unique_direction (p : Point) {d e} (eq : p + delta d = p + delta e) : d = e :=
  (by decide : ∀ i j : Fin 4, delta i = delta j → i = j) _ _ (add_left_cancel eq)

theorem opened (good : P.GraftRule edge) (x : P.Corner) :
    (P.mat (P.full edge)).Used x.1 x.2 ↔ P.OpenSide x ∨ edge x.1.val x.2 := by
  rcases x with ⟨⟨p, h⟩, d⟩
  constructor
  · rintro ⟨hq, ⟨e, he, v⟩ | ⟨e, he, v⟩⟩
    · have eq : d = e := unique_direction p he
      subst e
      exact v.imp_left fun ⟨_, u⟩ => u
    have eq : e = d + 2 := unique_direction (p + delta d) (he.symm.trans (reverse _ _).symm)
    subst e
    rcases v with ⟨_, op⟩ | g
    · obtain ⟨⟨b, i⟩, ⟨hb, hi⟩, on⟩ := P.partner _ op
      have ep : b.val = p := hb.trans (reverse p d)
      have ed : i = d := hi.trans ((by decide : ∀ k : Fin 4, k + 2 + 2 = k) d)
      rw [show b = ⟨p, h⟩ from Subtype.ext ep, ed] at on
      exact .inl on
    have back := (good _ _ g).2.2.1
    rw [reverse, (by decide : ∀ k : Fin 4, k + 2 + 2 = k) d] at back
    exact .inr back
  intro v
  refine ⟨?_, .inl ⟨d, rfl, v.imp_left fun e => ⟨h, e⟩⟩⟩
  rcases v with op | g
  · obtain ⟨y, hy, -⟩ := P.partner _ op
    exact hy.1 ▸ y.1.property
  exact (good _ _ g).2.1

theorem joins (good : P.GraftRule edge) :
    ContourTransfer.Wiring (P.mat (P.full edge)).seams P.closedMap
      (fun b => index b.val ∈ Set.range P.tileOf) P.jackSide P.mate P.turn := by
  let S := P.mat (P.full edge)
  let D := P.parts emptyBond
  have active : (fun b : P.Paper => index b.val ∈ Set.range P.tileOf) = D.active :=
    funext fun b => propext (P.active emptyBond b).symm
  have cross (x y) (e : P.Across x y) (op : P.OpenSide x) : S.exchange x = y := by
    have h := (P.opened edge good x).mpr (.inl op)
    exact (S.cross h).trans (Prod.ext (Subtype.ext e.1.symm) e.2.symm)
  have keep (x) (e : P.closedMap.across x ≠ x) : S.exchange x = P.closedMap.across x :=
    cross x _ (P.facing_internal x e) (.inl e)
  suffices wired : ContourTransfer.Wiring S.seams P.closedMap D.active P.jackSide P.mate P.turn from
    active.symm ▸ wired
  refine Fragments.wiring (P.packet emptyBond) P.forest ?_ (P.stub_injective emptyBond)
    _ P.mate ?_ keep ?_
  · intro k
    obtain ⟨⟨i, t⟩, rfl⟩ := P.key_bijective.2 k
    exact ⟨i, t, rfl⟩
  · intro k
    by_cases e : P.mate k = k
    · rw [e]
      rcases k with j | j | j | ⟨a, k, i, (_ | _)⟩
      · change S.exchange (P.stub emptyBond (.mark j)) = _
        rw [mark_stub]
        exact S.fixed (P.unused_mark _ j)
      all_goals cases e
    exact cross _ _ (P.face_mate k e) (.inr ⟨k, rfl, e⟩)
  intro x a b away
  by_cases e : P.closedMap.across x = x
  · change S.exchange x = P.closedMap.across x
    rw [e]
    by_cases h : S.Used x.1 x.2
    · rcases (P.opened edge good x).mp h with (old | ⟨k, he, -⟩) | g
      · exact (old e).elim
      · exact (away ⟨k, he.symm⟩).elim
      have off := (good _ _ g).2.2.2 ((P.active emptyBond _).mp a)
      change D.active (S.exchange x).1 at b
      rw [show S.exchange x = _ from S.cross h] at b
      exact (off ((P.active emptyBond _).mp b)).elim
    exact S.fixed h
  exact keep x e

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

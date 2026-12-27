/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Locations
import Mathlib.Tactic.FinCases

/-!
# The switch rectangles in global block coordinates

Scale the bounds of the logical segments to the grid of tiles. Every
switch lies within its own tile and the index and the inverse rotation
therefore recover both its site and its local rectangle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Block Tile

variable (P : Plan)

/-- Bounds in tiles. -/
def OnBoard (v : Point) := 0 ≤ v.1 ∧ v.1 < 1536 * (P.cols : ℤ) ∧
  0 ≤ v.2 ∧ v.2 < 13056 * (P.rows : ℤ)

/-- Bounds in blocks. -/
def InGrid (p : Point) := 0 ≤ p.1 ∧ p.1 < 521 * 1536 * (P.cols : ℤ) ∧
  0 ≤ p.2 ∧ p.2 < 521 * 13056 * (P.rows : ℤ)

theorem in_grid (p : Point) : P.InGrid p ↔ P.OnBoard (index p) := by
  simp only [InGrid, OnBoard, index]
  omega

theorem on_run (e : P.Edge) {p : Point} (h : e.val.scaled.box.Has p) : P.OnBoard p := by
  simp only [OnBoard, Box.Has, Tile.Run.scaled, Tile.Run.box, dilate] at h ⊢
  rcases e.property with ⟨i, j, hi, hj, hr⟩ | ⟨i, j, hi, hj, join⟩
  · have bound := limits hr
    simp only [Tile.Run.box] at bound
    omega
  rcases join with ⟨lt, eq⟩ | ⟨lt, eq⟩ <;> rw [eq] at h <;>
    simp only [east, south, origin, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one] at h <;>
    omega

theorem site_bound (x : P.drawing.circuit.Port) : P.OnBoard (P.drawing.site x) := by
  rcases x with ⟨⟨e, ⟨k, hk⟩⟩, b⟩
  obtain ⟨a, c⟩ := P.drawing.bounds e k hk
  cases b
  · exact P.on_run e (Tile.Run.inside (axial e) (a.le.trans c))
  · exact P.on_run e (Tile.Run.inside (axial e) c)

/-- Placement of a numbered switch within its signal. -/
noncomputable def station (h : P.drawing.Hub) := (P.drawing.chair h).1

noncomputable def angle (h : P.drawing.Hub) :=
  (P.drawing.template (P.drawing.rep (P.station h))).turn

noncomputable def baseBlock (h : P.drawing.Hub) :=
  put (P.station h).val (P.angle h) (P.drawing.wheel h).origin

noncomputable def atBlock (h : P.drawing.Hub) (p : Point) := P.baseBlock h + spin (P.angle h) p

noncomputable def span (h : P.drawing.Hub) := Net.span P.drawing.degree h

theorem rotate_add (h : P.drawing.Hub) (p : Point) : P.atBlock h p =
    put (P.station h).val (P.angle h) ((P.drawing.wheel h).origin + p) := by
  unfold atBlock baseBlock put
  generalize P.angle h = d
  fin_cases d <;> simp [spin, Prod.ext_iff] <;> omega

theorem placed (h : P.drawing.Hub) {p : Point} (hp : Core.Inside (P.span h) p) :
    P.InGrid (P.atBlock h p) ∧ index (P.atBlock h p) = (P.station h).val ∧
      localPoint (P.atBlock h p) (P.angle h) = (P.drawing.wheel h).origin + p := by
  have box : (P.drawing.wheel h).box.Has ((P.drawing.wheel h).origin + p) := by
    rw [Wheel.has, add_sub_cancel_left, P.drawing.width]
    exact hp
  have sq := (Wheel.clear (P.drawing.wheel_mem h) box).1
  have on := P.site_bound (P.drawing.rep (P.station h))
  rw [(P.drawing.rep_spec _).1] at on
  rw [P.in_grid, P.rotate_add, index_put _ _ _ sq, local_put _ _ _ sq]
  exact ⟨on, rfl, rfl⟩

theorem disjoint {h k : P.drawing.Hub} {p q : Point} (hp : Core.Inside (P.span h) p)
    (hq : Core.Inside (P.span k) q) (eq : P.atBlock h p = P.atBlock k q) : h = k := by
  obtain ⟨-, a, b⟩ := P.placed h hp
  obtain ⟨-, c, d⟩ := P.placed k hq
  rw [eq] at a b
  have st : P.station h = P.station k := Subtype.ext (a.symm.trans c)
  have rot : P.angle h = P.angle k := by rw [angle, angle, st]
  rw [rot] at b
  have mem : P.drawing.wheel h ∈
      wheels (P.drawing.template (P.drawing.rep (P.station k))).shape := by
    rw [← st]
    exact P.drawing.wheel_mem h
  apply P.drawing.wheel_inj st
  apply Wheel.unique mem (P.drawing.wheel_mem k) (p := localPoint (P.atBlock k q) (P.angle k))
  · rw [b, Wheel.has, add_sub_cancel_left, P.drawing.width]; exact hp
  · rw [d, Wheel.has, add_sub_cancel_left, P.drawing.width]; exact hq

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

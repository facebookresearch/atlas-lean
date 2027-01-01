/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Core
import Mathlib.Tactic.FinCases

/-!
# Reading a drawing in cells

Block corners have indices `0,1,2,3` clockwise from the northwest. The
side starting at a corner has the same index. Thus the normal to side zero
points north, while the step along that side points east. The arrow codes
are those of `MovesInDirection`, not the side indices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Block

variable {i : OrientalHouseInstance} {x y : Cell i} {p q : Point} {d e : Fin 4}

/-- Physical position of a cell in column-row order. -/
def pos (x : Cell i) : Point := (x.2.val, x.1.val)

/-- Compass codes in clockwise order. -/
def code : Fin 4 → ℕ := ![1, 4, 2, 3]

/-- Displacement by one unit in a compass direction. -/
def delta : Fin 4 → Point := ![(0, -1), (1, 0), (0, 1), (-1, 0)]

/-- Position of corner `d` of a block. -/
def corner (p : Point) (d : Fin 4) : Point :=
  (2 * p.1, 2 * p.2) + ![(0, 0), (1, 0), (1, 1), (0, 1)] d

/-- The frame after rotating the north normal to `d`. -/
def frame (d : Fin 4) : Frame where
  n := code d
  s := code (d + 2)
  w := code (d + 3)
  e := code (d + 1)
  rotation := by fin_cases d <;> decide

/-- Place a local `(column,row)` displacement from the top left corner
of the unrotated block, with that corner now at `d`. -/
def place (p : Point) (d : Fin 4) (a : Point) : Point :=
  corner p d + ![a, (-a.2, a.1), (-a.1, -a.2), (a.2, -a.1)] d

theorem pos_inj (h : pos x = pos y) : x = y := by
  exact Prod.ext (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.snd h)))
    (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.fst h)))

/-- The four compass codes describe exactly the four unit vectors. -/
theorem moves (d : Fin 4) : MovesInDirection x y (code d) ↔ pos y = pos x + delta d := by
  fin_cases d <;> simp [MovesInDirection, code, delta, pos, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem adjacent : (∃ n, MovesInDirection x y n) ↔ Neighbor (pos x) (pos y) := by
  simp only [MovesInDirection, exists_or, exists_eq_left, Neighbor, pos, Fin.ext_iff]
  omega

/-- Distinct blocks have disjoint sets of corners and each block has four distinct corners. -/
theorem corner_inj (h : corner p d = corner q e) : p = q ∧ d = e := by
  fin_cases d <;> fin_cases e <;> simp [corner, Prod.ext_iff] at h ⊢ <;> omega

/-- The step around a free side is in the direction following its outward normal. -/
theorem along (p : Point) (d : Fin 4) :
    corner p (d + 1) = corner p d + delta (d + 1) := by
  fin_cases d <;> norm_num [corner, delta, Prod.ext_iff]

/-- Exchanging destinations with the facing side of the neighboring block
gives a unit step along the normal. -/
theorem across (p : Point) (d : Fin 4) :
    corner (p + delta d) (d + 2 + 1) = corner p d + delta d := by
  fin_cases d <;> norm_num [corner, delta, Prod.ext_iff] <;> omega

/-- In the two local rows, rotation preserves grid adjacency. -/
theorem near (p : Point) (d : Fin 4) (a b : ℕ × ℕ) (ha : a.1 < 2) (hb : b.1 < 2) :
    Neighbor (place p d (a.2, a.1)) (place p d (b.2, b.1)) ↔ Switch.near a b := by
  fin_cases d <;> simp [Neighbor, place, Switch.near] <;> omega

/-- A unit move in the local frame is the corresponding rotated unit move on the board. -/
theorem step (p : Point) (d e : Fin 4) (a : Point) :
    place p d (a + delta e) = place p d a + delta (d + e) := by
  fin_cases d <;> fin_cases e <;> norm_num [place, delta, Prod.ext_iff] <;> omega

/-- Local offsets and block displacements agree at every corner. -/
theorem tile (p : Point) (d e : Fin 4) (a : Point) :
    place p d (corner a e) = corner (p + ![a, (-a.2, a.1), (-a.1, -a.2), (a.2, -a.1)] d)
      (d + e) := by
  fin_cases d <;> fin_cases e <;> norm_num [place, corner, Prod.ext_iff] <;> omega

variable {w : ℕ}

/-- In slot `j`, the switch side facing the spoke is north on top and south below. -/
def face (j : Fin (2 * w)) : Fin 4 := if j.val < w then 0 else 2

/-- The two cell positions in a slot are exactly the corners on its exposed side. -/
theorem pair (j : Fin (2 * w)) :
    corner (Core.column j, 0) (face j) = (↑(Switch.source j).2, ↑(Switch.source j).1) ∧
    corner (Core.column j, 0) (face j + 1) = (↑(Switch.sink j).2, ↑(Switch.sink j).1) := by
  by_cases h : j.val < w <;>
    norm_num [corner, Core.column, Switch.source, Switch.sink, face, h, Prod.ext_iff]
  omega

/-- Every corner on the hub has a unique slot and role. -/
theorem slots (c : ℤ) (hc : 0 ≤ c) (hc' : c < w) (d : Fin 4) :
    ∃! j : Fin (2 * w), Core.column j = c ∧ (face j = d ∨ face j + 1 = d) := by
  by_cases top : d = 0 ∨ d = 1
  · let j : Fin (2 * w) := ⟨c.toNat, by omega⟩
    have h : j.val < w := by dsimp only [j]; omega
    refine ⟨j, ?_, ?_⟩
    · simp only [Core.column, face, h, ite_true]
      exact ⟨by dsimp only [j]; omega, top.imp Eq.symm Eq.symm⟩
    · intro k hk
      apply Fin.ext
      unfold Core.column face at hk
      split_ifs at hk <;> dsimp only [j] <;> omega
  · have bot : d = 2 ∨ d = 3 := by omega
    let j : Fin (2 * w) := ⟨2 * w - 1 - c.toNat, by omega⟩
    have h : ¬ j.val < w := by dsimp only [j]; omega
    refine ⟨j, ?_, ?_⟩
    · simp only [Core.column, face, h, ite_false]
      exact ⟨by dsimp only [j]; omega, bot.imp Eq.symm Eq.symm⟩
    · intro k hk
      apply Fin.ext
      unfold Core.column face at hk
      split_ifs at hk <;> dsimp only [j] <;> omega

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Block

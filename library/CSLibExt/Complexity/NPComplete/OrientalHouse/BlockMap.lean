/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Vertex
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Exterior
import Mathlib.Tactic.FinCases

/-!
# Addresses in a patch of rotated tiles

The canonical tile has 521 blocks per side, indexed from −260 to 260.
Integer division recovers the tile from a block, independently of the
orientation chosen inside that tile. On touching boundaries the offsets
of the five tracks are reversed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

open Block

/-- Rotate an offset about the center of a tile. -/
def spin (d : Fin 4) (p : Point) : Point :=
  ![p, (-p.2, p.1), (-p.1, -p.2), (p.2, -p.1)] d

/-- Address of the center block of tile `v`. -/
def center (v : Point) : Point := (521 * v.1 + 260, 521 * v.2 + 260)

/-- A block address after the tile has been turned. -/
def put (v : Point) (d : Fin 4) (p : Point) := center v + spin d p

/-- The tile containing a block. `localPoint` gives the offset in its frame. -/
def index (b : Point) : Point := (b.1 / 521, b.2 / 521)

def localPoint (b : Point) (d : Fin 4) := spin (-d) (b - center (index b))

/-- Boundary block at clockwise offset `t` from the midpoint of side `d`. -/
def rimBlock (d : Fin 4) (t : ℤ) : Point := spin d (t, -260)

theorem index_put (v p : Point) (d : Fin 4) (hp : square.Has p) : index (put v d p) = v := by
  simp only [square, Box.Has] at hp
  fin_cases d <;> simp [index, put, center, spin, Prod.ext_iff] <;> omega

theorem local_put (v p : Point) (d : Fin 4) (hp : square.Has p) :
    localPoint (put v d p) d = p := by
  rw [localPoint, index_put v p d hp, put, add_sub_cancel_left]
  fin_cases d <;> simp [spin]

theorem split (b : Point) (d : Fin 4) :
    square.Has (localPoint b d) ∧ put (index b) d (localPoint b d) = b := by
  fin_cases d <;> simp [square, Box.Has, localPoint, spin, put, center, index] <;> omega

theorem step (v p : Point) (d e : Fin 4) :
    put v d (p + delta e) = put v d p + delta (d + e) := by
  fin_cases d <;> fin_cases e <;> simp [put, spin, delta, Prod.ext_iff] <;> omega

/-- On opposite sides the terminal with offset `t` connects to offset `-t`. -/
theorem match_rim (v : Point) (d : Fin 4) (t : ℤ) :
    put v 0 (rimBlock d t) + delta d = put (v + delta d) 0 (rimBlock (d + 2) (-t)) := by
  fin_cases d <;> simp [put, center, rimBlock, spin, delta, Prod.ext_iff] <;> omega

theorem Template.contact (T : Template) (v : Point) (i : T.Index) (t : ℤ) :
    put v T.turn (terminal (centers T.shape)[i] t) = put v 0 (rimBlock (T.bearing i) t) := by
  unfold put terminal Template.bearing
  generalize (centers T.shape)[i] = c
  generalize T.turn = d
  fin_cases d <;> split_ifs <;> simp [*, rimBlock, spin]

/-- Every cell has a unique block and corner, including on the edge of the patch. -/
theorem cell_split (p : Point) : ∃! x : Point × Fin 4, corner x.1 x.2 = p := by
  let q : Point := (p.1 / 2, p.2 / 2)
  have someCorner : ∃ d, corner q d = p := by
    by_cases hx : p.1 % 2 = 0 <;> by_cases hy : p.2 % 2 = 0
    · exact ⟨0, by simp [q, corner, Prod.ext_iff]; omega⟩
    · exact ⟨3, by simp [q, corner, Prod.ext_iff]; omega⟩
    · exact ⟨1, by simp [q, corner, Prod.ext_iff]; omega⟩
    · exact ⟨2, by simp [q, corner, Prod.ext_iff]; omega⟩
  obtain ⟨d, hd⟩ := someCorner
  refine ⟨(q, d), hd, fun x hx => ?_⟩
  exact Prod.ext (corner_inj (hx.trans hd.symm)).1 (corner_inj (hx.trans hd.symm)).2

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

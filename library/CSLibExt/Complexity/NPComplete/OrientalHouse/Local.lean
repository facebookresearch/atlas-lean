/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Compiler
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Matrix

/-!
# Locality of the segments in a patch

In the scaled drawing the width of a patch is 1536 tiles and its height
is 13056 tiles. Projecting a global segment onto one such patch needs
only the two literal flags and the four boundary flags. The local list
includes both halves of each possible join, keeping the original
orientation so that the subdivision offsets do not change.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Crossing Tile

namespace Location

/-- All original runs which can reach a tile of the patch. -/
def runs (l : Location) := panel l.mask ++
  (if l.west then [] else [⟨(-1, 544), (0, 544)⟩]) ++
  (if l.east then [] else [⟨(127, 544), (128, 544)⟩]) ++
  (if l.north then [] else [⟨(64, -1), (64, 0)⟩]) ++
  (if l.south then [] else [⟨(64, 1087), (64, 1088)⟩])

/-- Local coordinates of a NAND or of a horizontal boundary constraint. -/
def gate (l : Location) (p : Point) : Bool :=
  (l.west && p == (0, 544)) || (l.east && p == (127, 544)) ||
    (Plan.gates (layers l.mask)).contains (p - (0, 32))

/-- Sign on a segment with both ends in the patch. -/
def invert (l : Location) (r : Tile.Run) : Bool :=
  (l.west && r.a == (0, 544)) ||
    (Plan.negatives (layers l.mask)).contains (r.a - (0, 32), r.b - (0, 32))

end Location

namespace Plan

variable (P : Plan) {i j : ℕ}

def flags (i j : ℕ) := locatePatch P.rows P.cols P.bits i j

/-- Offset of the dilated patch in tile coordinates. -/
def offset (i j : ℕ) : Point := (1536 * (j : ℤ), 13056 * (i : ℤ))

/-- The whole scaled run translates as a rigid segment. -/
theorem locate_shift (i j k : ℕ) (r : Tile.Run) :
    (r.shift (origin i j)).locate k = offset i j + r.locate k := by
  simp only [Tile.Run.locate, Tile.Run.shift, dilate, origin, offset, Prod.fst_add, Prod.snd_add,
    add_lt_add_iff_left]
  split_ifs <;> apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem pitch_shift (i j : ℕ) (r : Tile.Run) : (r.shift (origin i j)).pitch = r.pitch := by
  simp [Tile.Run.shift, Tile.Run.pitch]

/-- Gate and sign information for all internal wires is local. -/
theorem local_data (i j : ℕ) (r : Tile.Run) (hr : r ∈ panel (P.flags i j).mask) :
    let l := P.flags i j
    let t := r.shift (origin i j)
    P.gate t.a = l.gate r.a ∧ P.gate t.b = l.gate r.b ∧ P.invert t = l.invert r := by
  have mem : r.shift (origin i j) ∈ P.inside i j := List.mem_map.mpr ⟨r, hr, rfl⟩
  have ha := belongs mem (Tile.Run.end_mem (.inl rfl))
  have hb := belongs mem (Tile.Run.end_mem (.inr rfl))
  simp only [gate, invert, ha, hb, beq_self_eq_true, Bool.true_and]
  refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩ <;>
    simp [Tile.Run.shift, Location.gate, Location.invert, flags, locatePatch]

/-- A run of the list is internal or translates to a unit join. -/
theorem local_cases (hi : i < P.rows) (hj : j < P.cols) (r : Tile.Run)
    (hr : r ∈ (P.flags i j).runs) :
    r ∈ panel (P.flags i j).mask ∨ P.Join (r.shift (origin i j)) := by
  simp only [Location.runs, List.mem_append, List.mem_ite_nil_left, List.mem_singleton,
    flags, locatePatch, decide_eq_true_eq] at hr
  rcases hr with (((hr | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩
  · exact .inl hr
  · refine .inr ⟨i, j - 1, hi, by omega, .inl ⟨by omega, ?_⟩⟩
    simp [east, Tile.Run.shift, origin, Prod.ext_iff]; omega
  · refine .inr ⟨i, j, hi, hj, .inl ⟨by omega, ?_⟩⟩
    simp [east, Tile.Run.shift, origin, Prod.ext_iff]; omega
  · refine .inr ⟨i - 1, j, by omega, hj, .inr ⟨by omega, ?_⟩⟩
    simp [south, Tile.Run.shift, origin, Prod.ext_iff]; omega
  · refine .inr ⟨i, j, hi, hj, .inr ⟨by omega, ?_⟩⟩
    simp [south, Tile.Run.shift, origin, Prod.ext_iff]; omega

/-- The translated local list contains only global edges. -/
theorem local_edge (hi : i < P.rows) (hj : j < P.cols) (r : Tile.Run)
    (hr : r ∈ (P.flags i j).runs) :
    P.Local (r.shift (origin i j)) ∨ P.Join (r.shift (origin i j)) :=
  (P.local_cases hi hj r hr).imp_left fun h => ⟨i, j, hi, hj, List.mem_map.mpr ⟨r, h, rfl⟩⟩

/-- Conversely, no segment other than a translated member of the list can
contribute to an in-bounds tile. -/
theorem global_edge (i j : ℕ) (e : P.Edge) (p : Point)
    (hp : 0 ≤ p.1 ∧ p.1 < 1536 ∧ 0 ≤ p.2 ∧ p.2 < 13056)
    (he : e.val.scaled.box.Has (offset i j + p)) :
    ∃ r ∈ (P.flags i j).runs, e.val = r.shift (origin i j) := by
  simp only [Location.runs, List.mem_append, flags, locatePatch, decide_eq_true_eq]
  rcases e.property with ⟨k, l, -, -, hr⟩ | ⟨k, l, hk, hl, h⟩
  · have lim := limits hr
    simp only [Tile.Run.scaled, Tile.Box.Has, Tile.Run.box, dilate, offset,
      Prod.fst_add, Prod.snd_add] at lim he
    have eq : i = k ∧ j = l := by omega
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp hr
    exact ⟨r, .inl (.inl (.inl (.inl hr))), eq.symm⟩
  rcases h with ⟨right, h⟩ | ⟨down, h⟩ <;> rw [h] at he ⊢
  · simp [Tile.Run.scaled, Tile.Box.Has, Tile.Run.box, dilate, east, origin, offset] at he
    have a : i = k := by omega
    subst k
    rcases show j = l ∨ j = l + 1 by omega with rfl | rfl
    · refine ⟨⟨(127, 544), (128, 544)⟩, .inl (.inl (.inr ?_)), ?_⟩
      · simp [ne_of_lt right]
      simp [east, Tile.Run.shift, origin, Prod.ext_iff]; omega
    · refine ⟨⟨(-1, 544), (0, 544)⟩, .inl (.inl (.inl (.inr (by simp)))), ?_⟩
      simp [east, Tile.Run.shift, origin, Prod.ext_iff]; omega
  · simp [Tile.Run.scaled, Tile.Box.Has, Tile.Run.box, dilate, south, origin, offset] at he
    have a : j = l := by omega
    subst l
    rcases show i = k ∨ i = k + 1 by omega with rfl | rfl
    · refine ⟨⟨(64, 1087), (64, 1088)⟩, .inr ?_, ?_⟩
      · simp [ne_of_lt down]
      simp [south, Tile.Run.shift, origin, Prod.ext_iff]; omega
    · refine ⟨⟨(64, -1), (64, 0)⟩, .inl (.inr (by simp)), ?_⟩
      simp [south, Tile.Run.shift, origin, Prod.ext_iff]; omega

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Layer
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Drawing

/-!
# Segments in the array of crossings

Each panel has its own rectangle of lattice points. A unit segment joins
each adjacent pair of panels. Its endpoints, but no other lattice points,
lie in the two rectangles. Reading off the rectangle of a point also
recovers the owner of each endpoint of a segment.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Tile Crossing

/-- The indices of an actual instance of the array construction. -/
structure Plan where
  rows : ℕ
  cols : ℕ
  bits : List Bool
  height : 0 < rows
  width : 0 < cols

namespace Plan

variable (P : Plan)

/-- Upper left corner of a patch. The first index is the row. -/
def origin (i j : ℕ) : Point := (128 * (j : ℤ), 1088 * (i : ℤ))

/-- Patch containing a nonnegative point. -/
def owner (p : Point) := (p.2.toNat / 1088, p.1.toNat / 128)

/-- Placement of one translated program. -/
def inside (i j : ℕ) := (panel (Logic.maskAt P.cols P.bits i j)).map
  (Tile.Run.shift (origin i j))

/-- Horizontal and vertical unit connections, oriented in increasing order. -/
def east (i j : ℕ) : Tile.Run :=
  ⟨origin i j + (127, 544), origin i (j + 1) + (0, 544)⟩

def south (i j : ℕ) : Tile.Run :=
  ⟨origin i j + (64, 1087), origin (i + 1) j + (64, 0)⟩

/-- Segments internal to one panel. -/
def Local (r : Tile.Run) := ∃ i j, i < P.rows ∧ j < P.cols ∧ r ∈ P.inside i j

/-- The drawing includes a join only when both panels exist. -/
def Join (r : Tile.Run) := ∃ i j, i < P.rows ∧ j < P.cols ∧
    (j + 1 < P.cols ∧ r = east i j ∨ i + 1 < P.rows ∧ r = south i j)

/-- Edges are the geometric segments themselves. -/
abbrev Edge := {r : Tile.Run // P.Local r ∨ P.Join r}

instance : Finite P.Edge := by
  let all := (List.range P.rows).flatMap fun i => (List.range P.cols).flatMap fun j =>
    east i j :: south i j :: P.inside i j
  have mem (e : P.Edge) : e.val ∈ all := by
    apply List.mem_flatMap.mpr
    rcases e.property with ⟨i, j, hi, hj, hr⟩ | ⟨i, j, hi, hj, h⟩
    · exact ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)⟩⟩
    refine ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩⟩
    rcases h with ⟨_, he⟩ | ⟨_, he⟩ <;> simp [he]
  let _ : Finite {r // r ∈ all} := all.finite_toSet.to_subtype
  exact Finite.of_injective (fun e : P.Edge => (⟨e.val, mem e⟩ : {r // r ∈ all}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {r // r ∈ all} => x.val) h))

theorem address (i j : ℕ) {p : Point} (h : 0 ≤ p.1 ∧ p.1 ≤ 127 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1087) :
    owner (origin i j + p) = (i, j) := by
  simp only [owner, origin, Prod.mk.injEq, Prod.fst_add, Prod.snd_add]
  omega

variable {P} {i j : ℕ} {r : Tile.Run}

/-- Internal segments never change owners and meet the edges of a patch
only at its four pins. -/
theorem limits (hr : r ∈ P.inside i j) :
    let x := 128 * (j : ℤ)
    let y := 1088 * (i : ℤ)
    x ≤ r.box.lo.1 ∧ r.box.hi.1 ≤ x + 127 ∧ y ≤ r.box.lo.2 ∧ r.box.hi.2 ≤ y + 1087 ∧
    (r.box.lo.1 = x ∨ r.box.hi.1 = x + 127 → r.a.2 = y + 544 ∧ r.b.2 = y + 544) ∧
    (r.box.lo.2 = y ∨ r.box.hi.2 = y + 1087 → r.a.1 = x + 64 ∧ r.b.1 = x + 64) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have h := (panel_clean _).2 s hs
  unfold InPanel at h
  simp only [(Tile.Run.box_shift _ _).1, (Tile.Run.box_shift _ _).2]
  simp only [Tile.Run.shift, origin, Prod.fst_add, Prod.snd_add]
  omega

theorem belongs (hr : r ∈ P.inside i j) {p} (hp : r.box.Has p) : owner p = (i, j) := by
  have h := limits hr
  unfold Tile.Box.Has at hp
  simp only [owner, Prod.mk.injEq]
  omega

theorem different (hr : P.Join r) : owner r.a ≠ owner r.b := by
  obtain ⟨i, j, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hr <;>
    simp only [east, south, address _ _ (p := (127, 544)) (by decide),
      address _ _ (p := (0, 544)) (by decide), address _ _ (p := (64, 1087)) (by decide),
      address _ _ (p := (64, 0)) (by decide), ne_eq, Prod.mk.injEq] <;> omega

theorem vertex (e : P.Edge) {p : Point} (hp : e.val.End p) :
    (owner p).1 < P.rows ∧ (owner p).2 < P.cols := by
  rcases e with ⟨r, ⟨i, j, hi, hj, hr⟩ | ⟨i, j, hi, hj, h⟩⟩
  · rw [belongs hr (Tile.Run.end_mem hp)]
    exact ⟨hi, hj⟩
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hp with rfl | rfl <;>
    simp only [east, south, origin, owner, Prod.fst_add, Prod.snd_add, Nat.cast_add,
      Nat.cast_one] <;> omega

theorem axial (e : P.Edge) : e.val.axial := by
  rcases e.property with ⟨i, j, -, -, hr⟩ | ⟨i, j, -, -, h⟩
  · exact ((panel_clean _).1.shifted _).axial _ hr
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
    simp [Tile.Run.axial, east, south, origin] <;> omega

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse

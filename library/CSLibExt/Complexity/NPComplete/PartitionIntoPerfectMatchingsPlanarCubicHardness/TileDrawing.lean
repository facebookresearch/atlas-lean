/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Grid
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Axes
import Mathlib.Tactic.IntervalCases

/-!
# Integer drawings of the matching blocks and their outgoing edges

A clause owns the six edges up to the array. An array block owns its edges going north and
east. In each of the seven local drawings the midpoint of every edge is strictly inside
the block rectangle, even when an endpoint lies on a side.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Drawing

/-- A clause or one of the six oriented array cells. -/
inductive Tile
  | clause
  | grid (a : Cell)

namespace Tile

/-- Internal graph represented by a tile. -/
def shape : Tile → Shape
  | .clause => .clause
  | .grid a => a.shape

/-- Local integer coordinates in vertex order, with center spacing 200 for the grid. -/
def coords : Tile → List Point
  | .clause =>
    [(650, -220), (430, -320), (600, -120), (800, -120),
     (400, -480), (400, -120), (150, -360), (200, -120),
     (0, -120), (850, -260), (820, -490), (1000, -120)]
  | .grid .vertical =>
    [(-34, -24), (-34, 26), (8, -22), (0, -80),
     (0, 80), (27, 20), (0, 41), (32, -47),
     (56, 54), (68, 54), (56, 66), (59, 57)]
  | .grid .horizontal =>
    [(-24, 34), (26, 34), (-22, -8), (-80, 0),
     (80, 0), (20, -27), (41, 0), (-47, -32),
     (56, 54), (68, 54), (56, 66), (59, 57)]
  | .grid .turnE =>
    [(-35, -15), (-24, 28), (4, -29), (0, -80),
     (80, 0), (16, -3), (14, 10), (19, -47),
     (56, 54), (68, 54), (56, 66), (59, 57)]
  | .grid .turnW =>
    [(35, -15), (24, 28), (-4, -29), (0, -80),
     (-80, 0), (-16, -3), (-14, 10), (-19, -47),
     (56, 54), (68, 54), (56, 66), (59, 57)]
  | .grid .cross =>
    [(-11, -59), (-11, -40), (3, -58), (0, -80),
     (0, -20), (9, -42), (0, -35), (11, -68),
     (0, -12), (80, 0), (0, 80), (-80, 0)]
  | .grid .idle =>
    [(-55, -55), (-43, -55), (-55, -43), (-52, -52),
     (40, 40), (52, 40), (40, 52), (43, 43),
     (-10, -10), (2, -10), (-10, 2), (-7, -7)]

/-- Position of vertex `i < 12` relative to the tile origin, defaulting to zero. -/
def atVertex (k : Tile) (i : ℕ) : Point := k.coords.getD i (0, 0)

/-- Offsets of the lower left and upper right corners of the tile rectangle. -/
def box : Tile → Point × Point
  | .clause => ((-80, -1200), (1120, -80))
  | .grid _ => ((-80, -80), (120, 120))

/-- An interval containing both ends of a coordinate projection, with the midpoint
strictly between its boundaries. -/
def inside (lo hi a b : ℤ) : Bool :=
  decide (lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi ∧ 2 * lo < a + b ∧ a + b < 2 * hi)

/-- Edges from this tile to the south or west terminals of adjacent grid cells. -/
def outgoing : Tile → List (Point × Point)
  | .clause => (List.range 6).map fun i =>
    (atVertex .clause (tip i), (200 * (i : ℤ), -80))
  | .grid a =>
    (if a.north < 12 then [(atVertex (.grid a) a.north, (0, 120))] else []) ++
    (if a.east < 12 then [(atVertex (.grid a) a.east, (120, 0))] else [])

/-- Segments of the local drawing, including all internal edges in increasing order
and the outgoing connections. -/
def segments (k : Tile) : List (Point × Point) :=
  k.outgoing ++ (List.range 12).flatMap fun i =>
    let p := k.shape.nb i
    ([p.1, p.2.1, p.2.2].filter fun j => decide (i < j ∧ j < 12)).map fun j =>
      (k.atVertex i, k.atVertex j)

private def separated (a b c d : Point) : Bool :=
  let u := a - b
  let v := c - d
  let normal (w : Point) : Point := (-w.2, w.1)
  [(1, 0), (0, 1), normal u, normal v, normal (u - v), normal (u + v)].any
    fun n => separates n a b c d

private def check (k : Tile) : Bool :=
  k.segments.all fun e =>
    inside k.box.1.1 k.box.2.1 e.1.1 e.2.1 &&
    inside k.box.1.2 k.box.2.2 e.1.2 e.2.2 &&
      k.segments.all fun f => e == f || separated e.1 e.2 f.1 f.2

private theorem checked (k : Tile) : k.check = true := by
  cases k with
  | clause => decide +kernel
  | grid a => cases a <;> decide +kernel

variable {k : Tile} {a b c d : Point} {i j : ℕ}

/-- Both projections of a local segment lie in the box with interior midpoint. -/
theorem contained (h : (a, b) ∈ k.segments) :
    inside k.box.1.1 k.box.2.1 a.1 b.1 ∧ inside k.box.1.2 k.box.2.2 a.2 b.2 :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked k) _ h)).1

/-- Any two distinct ordered segments listed for the same tile have a separating projection. -/
theorem apart (h : (a, b) ∈ k.segments) (h' : (c, d) ∈ k.segments)
    (hne : (a, b) ≠ (c, d)) : Apart a b c d := by
  have q := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked k) _ h)).2
  have v := Bool.or_eq_true_iff.mp (List.all_eq_true.mp q _ h')
  obtain ⟨n, _, e⟩ := List.any_eq_true.mp (v.resolve_left (fun eq => hne (eq_of_beq eq)))
  exact ⟨n, e⟩

/-- The twelve vertex positions of each tile are distinct. -/
theorem injective (hi : i < 12) (hj : j < 12) (h : k.atVertex i = k.atVertex j) : i = j := by
  have check : ∀ i j : Fin 12, k.atVertex i = k.atVertex j → i.val = j.val := by
    cases k with
    | clause => decide +kernel
    | grid g => cases g <;> decide +kernel
  exact check ⟨i, hi⟩ ⟨j, hj⟩ h

/-- Each vertex `i < 12` lies in the tile box, strictly below its top and left of
its right side. -/
theorem vertex_bounds (k : Tile) (hi : i < 12) :
    k.box.1.1 ≤ (k.atVertex i).1 ∧ (k.atVertex i).1 < k.box.2.1 ∧
    k.box.1.2 ≤ (k.atVertex i).2 ∧ (k.atVertex i).2 < k.box.2.2 := by
  have check : ∀ i : Fin 12,
      k.box.1.1 ≤ (k.atVertex i).1 ∧ (k.atVertex i).1 < k.box.2.1 ∧
      k.box.1.2 ≤ (k.atVertex i).2 ∧ (k.atVertex i).2 < k.box.2.2 := by
    cases k with
    | clause => decide
    | grid g => cases g <;> decide
  exact check ⟨i, hi⟩

/-- An internal edge with `i < 12` and `i < j` is listed in its local drawing. -/
theorem internal (hi : i < 12) (hlt : i < j) (he : k.shape.internal i j) :
    (k.atVertex i, k.atVertex j) ∈ k.segments := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩)
  exact List.mem_filter.mpr ⟨by simpa only [List.mem_cons, List.not_mem_nil, or_false] using he.2,
    decide_eq_true ⟨hlt, he.1⟩⟩

/-- For `i < 6`, the segment from terminal `tip i` to `(200 * i, -80)` is listed in
the clause drawing. -/
theorem base (hi : i < 6) :
    (atVertex .clause (tip i), (200 * (i : ℤ), -80)) ∈ segments .clause :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- If the south side is present, vertex three lies at `(0, -80)`. -/
theorem south {g : Cell} (h : g.south < 12) : atVertex (.grid g) 3 = (0, -80) := by
  cases g <;> first | rfl | exact absurd h (by decide)

/-- If the west terminal is present, its local position is `(-80, 0)`. -/
theorem west {g : Cell} (h : g.west < 12) : atVertex (.grid g) g.west = (-80, 0) := by
  cases g <;> first | rfl | exact absurd h (by decide)

/-- If the north terminal is present, the segment to `(0, 120)` is listed. -/
theorem up {g : Cell} (h : g.north < 12) :
    (atVertex (.grid g) g.north, (0, 120)) ∈ segments (.grid g) := by
  apply List.mem_append_left
  unfold outgoing
  simp only [h, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- If the east terminal is present, the segment to `(120, 0)` is listed. -/
theorem across {g : Cell} (h : g.east < 12) :
    (atVertex (.grid g) g.east, (120, 0)) ∈ segments (.grid g) := by
  apply List.mem_append_left
  unfold outgoing
  simp only [h, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_singleton_self _)

end Tile
end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Drawing

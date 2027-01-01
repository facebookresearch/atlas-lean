/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.PathTests

/-!
# The cells of the reduction and their drawings

The graph of the reduction is assembled from cells with `77` vertices each, placed on a rectangular
array. The vertices `0`, `1`, `2`, `3` of a cell are its ports towards the north, south, east and
west neighbour.

* `Cell.tile b` is the crossing of a clause column with a literal row; the bit `b` says whether the
  literal belongs to the clause. Its vertices `0, …, 16` carry four cliques of size four.
* `Cell.top` and `Cell.bottom` close a clause column, `Cell.lower` and `Cell.upper` join the rows of
  the two literals of a variable, and `Cell.blank` has no edges.
* An anchor is a copy of a graph with ten vertices whose first three are joined to a host. The
  anchors of a cell occupy the vertices from `17` on, and the remaining vertices are isolated.

A `Drawing` gives paths with at most one bend for the vertices of a cell. The theorems at the end of
the module check one drawing for each state of a cell: the contacts are the edges of the cell
(`drawingFine`), and the paths keep to the region of the cell and reach the port lines as the state
says (`layoutFine`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

open CliqueBOneVPG (BendPath)

/-! ### Cells -/

/- The kinds of cells of the array. -/
inductive Cell
  /- The crossing of a clause column with a literal row. -/
  | tile (b : Bool)
  /- The upper end of a clause column. -/
  | top
  /- The lower end of a clause column. -/
  | bottom
  /- The end of the row of a positive literal. -/
  | lower
  /- The end of the row of a negative literal. -/
  | upper
  /- A cell without edges. -/
  | blank

/- The edges among the ten vertices of an anchor. -/
def anchorEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 5), (0, 9), (1, 2), (1, 4), (1, 5), (1, 7), (2, 6), (2, 7), (3, 4),
    (3, 5), (3, 6), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 9), (6, 7), (6, 8),
    (8, 9)]

/- The edges of a tile among its first seventeen vertices, without the edge that marks a literal
outside the clause: four cliques of size four and seven further edges. -/
def tileEdges : List (ℕ × ℕ) :=
  [(4, 6), (4, 8), (4, 14), (6, 8), (6, 14), (8, 14),
    (0, 5), (0, 10), (0, 12), (5, 10), (5, 12), (10, 12),
    (2, 7), (2, 11), (2, 15), (7, 11), (7, 15), (11, 15),
    (3, 9), (3, 13), (3, 16), (9, 13), (9, 16), (13, 16),
    (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (1, 14), (1, 16)]

/- The edges of a cell among its first seventeen vertices. -/
def Cell.core : Cell → List (ℕ × ℕ)
  | tile b => if b then tileEdges else (1, 15) :: tileEdges
  | lower => [(0, 3)]
  | upper => [(1, 3)]
  | top => []
  | bottom => []
  | blank => []

/- The hosts of the anchors of a cell. -/
def Cell.hosts : Cell → List ℕ
  | tile _ => [4, 5, 7, 9, 11, 13]
  | top => [1, 1]
  | bottom => [0, 0]
  | lower => [3, 0]
  | upper => [3, 1]
  | blank => []

/- The edges of an anchor with first vertex `s` and host `h`. -/
def anchorBlock (h s : ℕ) : List (ℕ × ℕ) :=
  (h, s) :: (h, s + 1) :: (h, s + 2) :: anchorEdges.map fun e => (s + e.1, s + e.2)

/- The edges of a cell. -/
def Cell.edges (c : Cell) : List (ℕ × ℕ) :=
  c.core ++ c.hosts.zipIdx.flatMap fun h => anchorBlock h.1 (17 + 10 * h.2)

/-! ### Drawings -/

/- The position of a tile in its clause column relative to a chosen true literal of the clause. -/
inductive Phase
  /- The tile is below the chosen literal. -/
  | below
  /- The tile belongs to the chosen literal. -/
  | here
  /- The tile is above the chosen literal. -/
  | above
  deriving DecidableEq

/- Paths for the vertices of a cell, on a coarse grid of mesh `8`: those of the first seventeen
vertices, where missing entries stand for isolated vertices, and the place and direction of each
anchor. Directions are coded by `0` (right), `1` (left), `2` (up) and `3` (down). -/
structure Drawing where
  /- The paths of the first vertices, on the coarse grid. -/
  core : List (ℕ × BendPath)
  /- The end of the host of each anchor, on the coarse grid, and the direction of the host. -/
  anchors : List ((ℕ × ℕ) × ℕ)

/- The paths of an anchor whose host arrives from the left at the point `(0, 1)`. -/
def anchorPaths : List BendPath :=
  [((0, 1), (0, 2), (1, 2)), ((0, 1), (0, 1), (1, 1)), ((0, 1), (0, 0), (1, 0)),
    ((2, 1), (2, 2), (1, 2)), ((1, 1), (1, 1), (2, 1)), ((1, 2), (1, 2), (1, 1)),
    ((2, 1), (2, 0), (1, 0)), ((1, 1), (1, 1), (1, 0)), ((2, 1), (3, 1), (3, 3)),
    ((1, 2), (1, 3), (3, 3))]

/- The point `p` of `anchorPaths` for an anchor at the coarse point `z` in direction `d`. -/
def anchorPoint (z : ℕ × ℕ) (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  match d with
  | 0 => (8 * z.1 + p.1, 8 * z.2 + p.2 - 1)
  | 1 => (8 * z.1 - p.1, 8 * z.2 + 1 - p.2)
  | 2 => (8 * z.1 + 1 - p.2, 8 * z.2 + p.1)
  | _ => (8 * z.1 + p.2 - 1, 8 * z.2 - p.1)

/- The path of an isolated vertex. -/
def sparePath (a : ℕ) : BendPath := ((93, 17 + a), (93, 17 + a), (94, 17 + a))

/- The path of the vertex `a` of a drawing. -/
def Drawing.path (d : Drawing) (a : ℕ) : BendPath :=
  if a < 17 then
    match d.core.lookup a with
    | some P => ((8 * P.1.1, 8 * P.1.2), (8 * P.2.1.1, 8 * P.2.1.2), (8 * P.2.2.1, 8 * P.2.2.2))
    | none => sparePath a
  else
    match d.anchors[(a - 17) / 10]?, anchorPaths[(a - 17) % 10]? with
    | some q, some P =>
      (anchorPoint q.1 q.2 P.1, anchorPoint q.1 q.2 P.2.1, anchorPoint q.1 q.2 P.2.2)
    | _, _ => sparePath a

/- The paths of a tile below the chosen literal of its clause, for a true literal. -/
def belowTrue : List (ℕ × BendPath) :=
  [(0, ((4, 12), (12, 12), (12, 11))), (1, ((8, 0), (8, 0), (8, 6))),
    (2, ((8, 8), (12, 8), (12, 7))), (3, ((0, 8), (3, 8), (3, 8))),
    (4, ((6, 8), (5, 8), (5, 7))), (5, ((13, 11), (5, 11), (5, 8))),
    (6, ((5, 7), (7, 7), (7, 7))), (7, ((8, 8), (7, 8), (7, 5))),
    (8, ((4, 7), (5, 7), (5, 7))), (9, ((3, 8), (4, 8), (4, 6))),
    (10, ((5, 9), (12, 9), (12, 11))), (11, ((13, 7), (8, 7), (8, 9))),
    (12, ((5, 9), (4, 9), (4, 13))), (13, ((5, 13), (3, 13), (3, 8))),
    (14, ((8, 4), (5, 4), (5, 7))), (15, ((7, 6), (12, 6), (12, 7))),
    (16, ((8, 3), (3, 3), (3, 8)))]

/- The paths of a tile below the chosen literal of its clause, for a false literal. -/
def belowFalse : List (ℕ × BendPath) :=
  [(0, ((12, 12), (4, 12), (4, 11))), (1, ((8, 0), (8, 0), (8, 6))),
    (2, ((16, 8), (13, 8), (13, 8))), (3, ((8, 8), (4, 8), (4, 7))),
    (4, ((10, 8), (11, 8), (11, 7))), (5, ((3, 11), (11, 11), (11, 8))),
    (6, ((12, 7), (11, 7), (11, 7))), (7, ((13, 8), (12, 8), (12, 6))),
    (8, ((11, 7), (9, 7), (9, 7))), (9, ((8, 8), (9, 8), (9, 5))),
    (10, ((11, 9), (12, 9), (12, 13))), (11, ((11, 13), (13, 13), (13, 8))),
    (12, ((11, 9), (4, 9), (4, 11))), (13, ((3, 7), (8, 7), (8, 9))),
    (14, ((8, 4), (11, 4), (11, 7))), (15, ((8, 3), (13, 3), (13, 8))),
    (16, ((9, 6), (4, 6), (4, 7)))]

/- The paths of a tile above the chosen literal of its clause, for a true literal. -/
def aboveTrue : List (ℕ × BendPath) :=
  [(0, ((8, 13), (8, 13), (8, 19))), (1, ((10, 7), (6, 7), (6, 9))),
    (2, ((11, 7), (12, 7), (12, 12))), (3, ((0, 8), (3, 8), (3, 8))),
    (4, ((9, 10), (7, 10), (7, 12))), (5, ((6, 12), (8, 12), (8, 13))),
    (6, ((7, 11), (8, 11), (8, 10))), (7, ((8, 11), (11, 11), (11, 6))),
    (8, ((7, 11), (4, 11), (4, 8))), (9, ((3, 8), (5, 8), (5, 8))),
    (10, ((8, 13), (10, 13), (10, 12))), (11, ((13, 12), (10, 12), (10, 11))),
    (12, ((8, 13), (4, 13), (4, 12))), (13, ((5, 12), (3, 12), (3, 8))),
    (14, ((4, 9), (8, 9), (8, 10))), (15, ((11, 7), (10, 7), (10, 11))),
    (16, ((6, 7), (3, 7), (3, 8)))]

/- The paths of a tile above the chosen literal of its clause, for a false literal. -/
def aboveFalse : List (ℕ × BendPath) :=
  [(0, ((8, 13), (8, 13), (8, 19))), (1, ((6, 7), (10, 7), (10, 9))),
    (2, ((16, 8), (13, 8), (13, 8))), (3, ((5, 7), (4, 7), (4, 12))),
    (4, ((7, 10), (9, 10), (9, 12))), (5, ((10, 12), (8, 12), (8, 13))),
    (6, ((9, 11), (12, 11), (12, 8))), (7, ((13, 8), (11, 8), (11, 8))),
    (8, ((9, 11), (8, 11), (8, 10))), (9, ((8, 11), (5, 11), (5, 6))),
    (10, ((8, 13), (12, 13), (12, 12))), (11, ((11, 12), (13, 12), (13, 8))),
    (12, ((8, 13), (6, 13), (6, 12))), (13, ((3, 12), (6, 12), (6, 11))),
    (14, ((12, 9), (8, 9), (8, 10))), (15, ((10, 7), (13, 7), (13, 8))),
    (16, ((5, 7), (6, 7), (6, 11)))]

/- The drawing of a tile in a phase, for a literal with truth value `t`. The tile of a chosen
literal has `b = t = true`. -/
def tileDrawing (b : Bool) (p : Phase) (t : Bool) : Drawing :=
  match p, t with
  | .below, true =>
    { core := if b then (1, ((8, 0), (8, 0), (8, 5))) :: belowTrue else belowTrue
      anchors := [((6, 8), 0), ((13, 11), 0), ((7, 5), 3), ((4, 6), 3),
        ((13, 7), 0), ((5, 13), 0)] }
  | .below, false =>
    { core := if b then (15, ((9, 3), (13, 3), (13, 8))) :: belowFalse else belowFalse
      anchors := [((10, 8), 1), ((3, 11), 1), ((12, 6), 3), ((9, 5), 3),
        ((11, 13), 1), ((3, 7), 1)] }
  | .above, true =>
    { core := if b then (1, ((9, 7), (6, 7), (6, 9))) :: aboveTrue else aboveTrue
      anchors := [((9, 10), 0), ((6, 12), 1), ((11, 6), 3), ((5, 8), 0),
        ((13, 12), 0), ((5, 12), 0)] }
  | .above, false =>
    { core := if b then (15, ((11, 7), (13, 7), (13, 8))) :: aboveFalse else aboveFalse
      anchors := [((7, 10), 1), ((10, 12), 0), ((11, 8), 1), ((5, 6), 3),
        ((11, 12), 1), ((3, 12), 1)] }
  | .here, _ =>
    { core := (1, ((8, 0), (8, 0), (8, 9))) :: (16, ((8, 7), (3, 7), (3, 8))) :: aboveTrue
      anchors := [((9, 10), 0), ((6, 12), 1), ((11, 6), 3), ((5, 8), 0),
        ((13, 12), 0), ((5, 12), 0)] }

/- The drawing of the upper end of a clause column. -/
def topDrawing : Drawing where
  core := [(1, ((5, 7), (5, 7), (11, 7)))]
  anchors := [((5, 7), 1), ((11, 7), 0)]

/- The drawing of the lower end of a clause column. -/
def bottomDrawing : Drawing where
  core := [(0, ((5, 12), (5, 12), (11, 12)))]
  anchors := [((5, 12), 1), ((11, 12), 0)]

/- The drawing of the end of the row of a positive literal with truth value `t`. -/
def lowerDrawing (t : Bool) : Drawing :=
  if t then
    { core := [(3, ((10, 8), (10, 8), (0, 8))), (0, ((11, 12), (6, 12), (6, 8)))]
      anchors := [((10, 8), 0), ((11, 12), 0)] }
  else
    { core := [(3, ((4, 6), (4, 10), (8, 10))), (0, ((8, 9), (8, 9), (8, 19)))]
      anchors := [((4, 6), 3), ((8, 9), 3)] }

/- The drawing of the end of the row of a negative literal with truth value `t`. -/
def upperDrawing (t : Bool) : Drawing :=
  if t then
    { core := [(3, ((10, 8), (10, 8), (0, 8))), (1, ((11, 7), (6, 7), (6, 8)))]
      anchors := [((10, 8), 0), ((11, 7), 0)] }
  else
    { core := [(3, ((4, 11), (4, 6), (8, 6))), (1, ((8, 11), (8, 11), (8, 0)))]
      anchors := [((4, 11), 2), ((8, 11), 2)] }

/- The drawing of a cell without edges. -/
def blankDrawing : Drawing := ⟨[], []⟩

/-! ### Checks -/

/- The vertices of the cell `c` are drawn as paths with at most one bend, whose contacts are the
edges of `c`. -/
def drawingFine (c : Cell) (d : Drawing) : Bool :=
  ((List.range 77).all fun a => isPath (d.path a) && (List.range a).all fun b =>
    fine (d.path b) (d.path a) && (!meets (d.path b) (d.path a) || c.edges.contains (b, a))) &&
  c.edges.all fun e => Nat.blt e.1 e.2 && Nat.blt e.2 77 && meets (d.path e.1) (d.path e.2)

/-! The cell of a drawing is the square with corners `(16, 16)` and `(112, 112)`; neighbouring cells
are `96` apart. A path can leave its cell only along one of the lines `x = 64` and `y = 64`. -/

/- The point lies inside the cell. -/
def inside (z : ℕ × ℕ) : Bool :=
  Nat.blt 16 z.1 && Nat.blt z.1 112 && Nat.blt 16 z.2 && Nat.blt z.2 112

/- The leg lies inside the cell, or on the part of the lines through the ports that reaches the
ports of the neighbours. -/
def legInRegion (q r : ℕ × ℕ) : Bool :=
  (inside q && inside r) ||
    (Nat.beq q.2 64 && Nat.beq r.2 64 && Nat.ble q.1 128 && Nat.ble r.1 128) ||
      (Nat.beq q.1 64 && Nat.beq r.1 64 && Nat.ble q.2 152 && Nat.ble r.2 152)

/- The line of the port of side `s` (`0` north, `1` south, `2` east, `3` west): the point where an
entering path of the neighbour ends, the next point outwards, and the point where a leaving path
ends. -/
def portLine (s : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  match s with
  | 0 => ((64, 96), (64, 97), (64, 152))
  | 1 => ((64, 56), (64, 55), (64, 0))
  | 2 => ((96, 64), (97, 64), (128, 64))
  | _ => ((32, 64), (31, 64), (0, 64))

/- The straight path from `p` to `q`. -/
def straight (p q : ℕ × ℕ) : BendPath := (p, p, q)

/- The side `s` of a drawing is in a given state. With `some true` the path of the port `s` leaves
the cell: it ends at the outer point of the port line, and no other path contains that point. With
`some false` it meets the port line exactly in the inner point, and no other path meets the line.
With `none` no path meets the line. -/
def sideFine (d : Drawing) (s : ℕ) : Option Bool → Bool
  | some true => isEnd (d.path s) (portLine s).2.2.1 (portLine s).2.2.2 &&
      (List.range 77).all fun a => Nat.beq a s ||
        !meets (d.path a) (straight (portLine s).2.2 (portLine s).2.2)
  | some false => meets (d.path s) (straight (portLine s).1 (portLine s).1) &&
      !meets (d.path s) (straight (portLine s).2.1 (portLine s).2.2) &&
      (List.range 77).all fun a => Nat.beq a s ||
        !meets (d.path a) (straight (portLine s).1 (portLine s).2.2)
  | none => (List.range 77).all fun a =>
      !meets (d.path a) (straight (portLine s).1 (portLine s).2.2)

/- All paths stay in the region of the cell, all but the leaving ones stay inside, and the sides are
in the states `st`. -/
def layoutFine (d : Drawing) (st : ℕ → Option Bool) : Bool :=
  ((List.range 77).all fun a =>
    legInRegion (d.path a).1 (d.path a).2.1 && legInRegion (d.path a).2.1 (d.path a).2.2 &&
      (st a == some true ||
        inside (d.path a).1 && inside (d.path a).2.1 && inside (d.path a).2.2)) &&
  (List.range 4).all fun s => sideFine d s (st s)

/- The states of the sides of a tile in phase `p`, for a literal with truth value `t`. -/
def tileSides (p : Phase) (t : Bool) (s : ℕ) : Option Bool :=
  match s with
  | 0 => some (p != .below)
  | 1 => some (p != .above)
  | 2 => some !t
  | 3 => some t
  | _ => none

/- The states of the sides of the upper end of a clause column. -/
def topSides (s : ℕ) : Option Bool := if s = 1 then some false else none

/- The states of the sides of the lower end of a clause column. -/
def bottomSides (s : ℕ) : Option Bool := if s = 0 then some false else none

/- The states of the sides of the end of the row of a positive literal with truth value `t`. -/
def lowerSides (t : Bool) (s : ℕ) : Option Bool :=
  match s with
  | 0 => some !t
  | 3 => some t
  | _ => none

/- The states of the sides of the end of the row of a negative literal with truth value `t`. -/
def upperSides (t : Bool) (s : ℕ) : Option Bool :=
  match s with
  | 1 => some !t
  | 3 => some t
  | _ => none

theorem tileDrawing_below_fine (b t : Bool) :
    drawingFine (.tile b) (tileDrawing b .below t) = true ∧
      layoutFine (tileDrawing b .below t) (tileSides .below t) = true := by
  cases b <;> cases t <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem tileDrawing_above_fine (b t : Bool) :
    drawingFine (.tile b) (tileDrawing b .above t) = true ∧
      layoutFine (tileDrawing b .above t) (tileSides .above t) = true := by
  cases b <;> cases t <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem tileDrawing_here_fine :
    drawingFine (.tile true) (tileDrawing true .here true) = true ∧
      layoutFine (tileDrawing true .here true) (tileSides .here true) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem topDrawing_fine :
    drawingFine .top topDrawing = true ∧ layoutFine topDrawing topSides = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem bottomDrawing_fine :
    drawingFine .bottom bottomDrawing = true ∧ layoutFine bottomDrawing bottomSides = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem lowerDrawing_fine (t : Bool) :
    drawingFine .lower (lowerDrawing t) = true ∧
      layoutFine (lowerDrawing t) (lowerSides t) = true := by
  cases t <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem upperDrawing_fine (t : Bool) :
    drawingFine .upper (upperDrawing t) = true ∧
      layoutFine (upperDrawing t) (upperSides t) = true := by
  cases t <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem blankDrawing_fine :
    drawingFine .blank blankDrawing = true ∧ layoutFine blankDrawing (fun _ => none) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

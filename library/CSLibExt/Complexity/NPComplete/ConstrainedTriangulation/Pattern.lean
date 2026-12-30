/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Segments

/-!
# The periodic point pattern and its finite checks

Around every point of a square lattice of side `8` lie eight points, the *star* of that lattice
point. Four neighboring stars bound a convex 12-gon, a *cell*, whose vertices are numbered
counterclockwise by `label`. Two neighboring cells face each other through a *port*, a pair of
points whose segment is not an edge. A port is crossed by exactly two edges, which cross each
other: the edge used is the Boolean value of the port.

`parts` lists the edges by the place they occupy, `chords h s n` the diagonals used in a cell whose
left and right ports have value `h`, whose lower port has value `s` and whose upper port has
value `n`. The checks at the end are evaluated by the kernel; each of them is a statement about
this fixed pattern, up to translation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

/-- A vertex address: the column and row of a lattice point and an index in its star. Valid star
indices are below `8`. -/
abbrev Node := ℕ × ℕ × ℕ

/-- An edge given by an ordered pair of vertex addresses. -/
abbrev Link := Node × Node

/-- The horizontal offset in a star, indexed counterclockwise from the right. Indices above `7`
use the offset at `7`. -/
def offX : ℕ → ℕ | 0 => 6 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 2 | 6 => 3 | _ => 4

/-- The vertical offset in a star, indexed counterclockwise from the right. Indices above `7` use
the offset at `7`. -/
def offY : ℕ → ℕ | 0 => 3 | 1 => 4 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 0 | _ => 2

/-- The position of a vertex, with lattice spacing `8` and offsets `offX` and `offY`. -/
def pos (u : Node) : Pt := (8 * u.1 + offX u.2.2, 8 * u.2.1 + offY u.2.2)

/-- Translation by whole columns and rows. -/
def shift (i j : ℕ) (u : Node) : Node := (u.1 + i, u.2.1 + j, u.2.2)

/-- Translation of an edge. -/
def shiftLink (i j : ℕ) (e : Link) : Link := (shift i j e.1, shift i j e.2)

/-- The twelve vertices of the cell above and to the right of `(0, 0)`, numbered counterclockwise
from the lower end of its left port. Indices above `11` give vertex `11`. -/
def label : ℕ → Node
  | 0 => (0, 0, 2) | 1 => (0, 0, 1) | 2 => (0, 0, 0) | 3 => (1, 0, 4) | 4 => (1, 0, 3)
  | 5 => (1, 0, 2) | 6 => (1, 1, 6) | 7 => (1, 1, 5) | 8 => (1, 1, 4) | 9 => (0, 1, 0)
  | 10 => (0, 1, 7) | _ => (0, 1, 6)

/-- The segment between two vertices of a cell. -/
def chord (e : ℕ × ℕ) : Link := (label e.1, label e.2)

/-- The location and, where relevant, the port or literal values associated with a pattern
edge. -/
inductive Part
  /-- An edge in a star. -/
  | star
  /-- An edge at the port between horizontally adjacent cells for value `b`. -/
  | across (b : Bool)
  /-- An edge at the port between vertically adjacent cells for value `b`. -/
  | along (b : Bool)
  /-- An unconditional cell diagonal. -/
  | inner
  /-- A diagonal for horizontal value `h` and lower port value `s`. -/
  | literal (h s : Bool)
  /-- An edge along the left boundary. -/
  | west
  /-- An edge along the right boundary. -/
  | east
  /-- An edge along the bottom boundary. -/
  | south
  /-- An edge along the top boundary. -/
  | north
  /-- A corner edge, with flags for the right and top sides. -/
  | corner (right top : Bool)
  deriving DecidableEq

/-- A condition on the column or row of the base point of an edge. -/
inductive Zone
  /-- Any index up to and including the last. -/
  | every
  /-- Any index strictly below the last. -/
  | below
  /-- The first index, zero. -/
  | first
  /-- The last index. -/
  | last
  deriving DecidableEq

/-- The index `i` satisfies the zone condition on a column or row in `0, …, K`. -/
def Zone.Holds (K i : ℕ) : Zone → Prop
  | every => i ≤ K
  | below => i < K
  | first => i = 0
  | last => i = K

/-- The condition on the column of the base point. -/
def Part.column : Part → Zone
  | star | across _ => .every
  | along _ | inner | literal _ _ | south | north => .below
  | west => .first
  | east => .last
  | corner r _ => if r then .last else .first

/-- The condition on the row of the base point. -/
def Part.row : Part → Zone
  | star | along _ => .every
  | across _ | inner | literal _ _ | west | east => .below
  | south => .first
  | north => .last
  | corner _ t => if t then .last else .first

/-- The five diagonals for a cell with left and right value `h`, lower value `s` and upper value
`n`, excluding the sides of the port triangles. -/
def chords : Bool → Bool → Bool → List (ℕ × ℕ)
  | false, false, true => [(0, 6), (0, 7), (0, 8), (1, 6), (3, 6)]
  | false, true, false => [(0, 2), (2, 9), (2, 10), (4, 9), (6, 9)]
  | true, false, true => [(3, 8), (3, 10), (3, 11), (4, 8), (5, 8)]
  | true, true, false => [(1, 5), (2, 5), (5, 11), (7, 11), (9, 11)]
  | false, false, false => [(0, 6), (0, 7), (0, 9), (1, 6), (3, 6)]
  | false, true, true => [(0, 6), (0, 7), (0, 8), (1, 6), (2, 6)]
  | true, false, false => [(1, 5), (3, 5), (5, 11), (7, 11), (9, 11)]
  | true, true, true => [(1, 5), (2, 5), (5, 11), (7, 11), (8, 11)]

/-- Pattern edges relative to their base lattice point, each paired with its part. -/
def parts : List (Part × Link) :=
  ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (1, 3), (3, 5), (5, 7), (7, 1),
      (1, 5)].map fun e => (.star, (0, 0, e.1), (0, 0, e.2))) ++
  [(.across false, (0, 0, 3), (0, 1, 7)), (.across false, (0, 0, 3), (0, 1, 6)),
    (.across false, (0, 0, 2), (0, 1, 7)), (.across true, (0, 0, 1), (0, 1, 5)),
    (.across true, (0, 0, 2), (0, 1, 5)), (.across true, (0, 0, 1), (0, 1, 6)),
    (.along false, (0, 0, 1), (1, 0, 5)), (.along false, (0, 0, 1), (1, 0, 4)),
    (.along false, (1, 0, 5), (0, 0, 0)), (.along true, (0, 0, 7), (1, 0, 3)),
    (.along true, (0, 0, 0), (1, 0, 3)), (.along true, (1, 0, 4), (0, 0, 7))] ++
  ([(0, 2), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (2, 5), (2, 9), (2, 10), (3, 6), (3, 8),
      (3, 10), (3, 11), (4, 8), (4, 9), (5, 8), (5, 11), (6, 9), (7, 11), (9, 11)].map
        fun e => (.inner, chord e)) ++
  [(.literal false false, chord (0, 9)), (.literal false true, chord (2, 6)),
    (.literal true false, chord (3, 5)), (.literal true true, chord (8, 11)),
    (.west, (0, 0, 3), (0, 1, 5)), (.west, (0, 0, 4), (0, 1, 5)), (.west, (0, 0, 4), (0, 1, 4)),
    (.east, (0, 0, 0), (0, 1, 0)), (.east, (0, 0, 1), (0, 1, 7)), (.east, (0, 0, 0), (0, 1, 7)),
    (.south, (1, 0, 6), (0, 0, 6)), (.south, (1, 0, 5), (0, 0, 7)), (.south, (1, 0, 5), (0, 0, 6)),
    (.north, (0, 0, 2), (1, 0, 2)), (.north, (0, 0, 1), (1, 0, 3)), (.north, (0, 0, 2), (1, 0, 3)),
    (.corner false false, (0, 0, 4), (0, 0, 6)), (.corner true false, (0, 0, 6), (0, 0, 0)),
    (.corner true true, (0, 0, 0), (0, 0, 2)), (.corner false true, (0, 0, 2), (0, 0, 4))]

/-- Whether an edge is used when the cell above and to the right of its lattice point has left
value `h`, lower value `s` and upper value `n`. -/
def used (h s n : Bool) (e : Part × Link) : Bool :=
  match e.1 with
  | .across b => h == b
  | .along b => s == b
  | .inner | .literal _ _ => (chords h s n).any fun c => decide (chord c = e.2)
  | _ => true

/-- A test for incompatible zones on a nontrivial axis, with `a = 0, 1, 2` denoting the previous,
same or next index, respectively. -/
def Zone.clash : ℕ → Zone → Zone → Bool
  | 0, .first, _ | 0, _, .last | 2, .last, _ | 2, _, .first => true
  | 1, .first, .last | 1, .last, .first | 1, .below, .last | 1, .last, .below => true
  | _, _, _ => false

/-- No compatible port values select both edges when their base points are `(1, 1)` and
`(a, b)`. -/
def valueClash (a b : ℕ) (e e' : Part × Link) : Bool :=
  [false, true].all fun h => [false, true].all fun s => [false, true].all fun n =>
    !used h s n e || [false, true].all fun h' => [false, true].all fun s' =>
      [false, true].all fun n' => !used h' s' n' e' ||
        !((b != 1 || h == h') && (a != 1 || (b != 2 || n == s') && (b != 0 || s == n') &&
          (b != 1 || s == s' && n == n')))

/-- The separation test `apart` applied to the positions of the endpoints of two edges. -/
def linksApart (e e' : Link) : Bool := apart (pos e.1) (pos e.2) (pos e'.1) (pos e'.2)

/-- Whether the two edges have the same endpoints in either order. -/
def sameLink (e e' : Link) : Bool := decide (e = e') || decide (e = (e'.2, e'.1))

/-- Whether each pair of pattern edges based at `(1, 1)` and `(a, b)` with `a, b < 3` is
separated, has the same endpoints or has incompatible zones or port values. -/
def usedApart : Bool :=
  parts.all fun e => parts.all fun e' => (List.range 3).all fun a => (List.range 3).all fun b =>
    linksApart (shiftLink 1 1 e.2) (shiftLink a b e'.2) ||
      sameLink (shiftLink 1 1 e.2) (shiftLink a b e'.2) ||
      Zone.clash a e.1.column e'.1.column || Zone.clash b e.1.row e'.1.row || valueClash a b e e'

/-- The separation, equality or incompatibility check `usedApart` succeeds for the pattern. -/
theorem usedApart_eq : usedApart = true := by decide +kernel

/-! ### Passing values through a cell -/

/-- The candidate edges in a cell and at its four ports, including the literal diagonals. -/
def nearby : List Link :=
  parts.flatMap fun e => match e.1 with
    | .inner | .literal _ _ => [e.2]
    | .across _ => [e.2, shiftLink 1 0 e.2]
    | .along _ => [e.2, shiftLink 0 1 e.2]
    | _ => []

/-- The four port segments and twelve diagonal probes of a cell. -/
def probes : List Link :=
  [(0, 11), (5, 6), (2, 3), (9, 8), (5, 9), (0, 3), (0, 5), (2, 11), (6, 8), (2, 8), (6, 11),
    (3, 9), (8, 11), (0, 9), (3, 5), (2, 6)].map chord

/-- Whether an edge equals a probe up to reversal or fails the separation test against it. -/
def hits (s e : Link) : Bool := sameLink s e || !linksApart s e

/-- For each probe and each pattern edge at relative offsets of at most one row and column, the
zones clash, the segments are separated or the edge is a nearby hit. -/
def hitsNearby : Bool :=
  probes.all fun s => parts.all fun e => (List.range 3).all fun a => (List.range 3).all fun b =>
    Zone.clash a .below e.1.column || Zone.clash b .below e.1.row ||
      linksApart (shiftLink 1 1 s) (shiftLink a b e.2) ||
      nearby.any fun o => hits s o && decide (shiftLink a b e.2 = shiftLink 1 1 o)

/-- The locality check `hitsNearby` succeeds for every probe of the cell. -/
theorem hitsNearby_eq : hitsNearby = true := by decide +kernel

/-- Each probe fails the separation test against itself in either orientation. -/
theorem probes_self : (probes.all fun s => !linksApart s s && !linksApart s (s.2, s.1)) = true := by
  decide +kernel

/-- The edge that crosses the port between two horizontally neighboring cells. -/
def acrossEdge (b : Bool) : Link := if b then ((0, 0, 1), (0, 1, 5)) else ((0, 0, 3), (0, 1, 7))

/-- The edge that crosses the port between two vertically neighboring cells. -/
def alongEdge (b : Bool) : Link := if b then ((0, 0, 7), (1, 0, 3)) else ((0, 0, 1), (1, 0, 5))

/-- The diagonal reserved for a literal with horizontal value `h` and lower port value `s`. -/
def literalEdge : Bool → Bool → Link
  | false, false => chord (0, 9)
  | false, true => chord (2, 6)
  | true, false => chord (3, 5)
  | true, true => chord (8, 11)

/-- The list contains port edges with equal horizontal values and, if the vertical values agree,
the corresponding literal diagonal. -/
def settled (l : List Link) : Bool :=
  [false, true].any fun h => [false, true].any fun s => [false, true].any fun n =>
    decide (acrossEdge h ∈ l) && decide (shiftLink 1 0 (acrossEdge h) ∈ l) &&
      decide (alongEdge s ∈ l) && decide (shiftLink 0 1 (alongEdge n) ∈ l) &&
      (s != n || decide (literalEdge h s ∈ l))

/-- Whether the crossing test succeeds for `e` and some edge in the list. -/
def blocked (e : Link) (l : List Link) : Bool :=
  l.any fun o => crosses (pos e.1) (pos e.2) (pos o.1) (pos o.2)

/-- The recursive test for whether the remaining probes force a settled set of port edges, given
the edges already selected. -/
def explore : List Link → List Link → Bool
  | [], l => settled l
  | s :: ss, l => settled l || (l.any (hits s) && explore ss l) ||
      nearby.all fun e => !hits s e || blocked e l || explore ss (e :: l)

/-- The port test succeeds for the full list of probes with no edges initially selected. -/
theorem explore_eq : explore probes [] = true := by decide +kernel

/-! ### The neighbors of a vertex -/

/-- A cell, side or corner of the grid with the relevant port values. -/
inductive Region
  /-- A cell with horizontal value `h`, lower value `s` and upper value `n`. -/
  | cell (h s n : Bool)
  /-- A left boundary region with horizontal port value `h`. -/
  | west (h : Bool)
  /-- A right boundary region with horizontal port value `h`. -/
  | east (h : Bool)
  /-- A bottom boundary region with vertical port value `s`. -/
  | south (s : Bool)
  /-- A top boundary region with vertical port value `s`. -/
  | north (s : Bool)
  /-- A corner region, with flags for the right and top sides. -/
  | corner (right top : Bool)

/-- The pattern edges whose part satisfies `p`, translated by `i` columns and `j` rows. -/
def pick (p : Part → Bool) (i j : ℕ) : List Link :=
  (parts.filter fun e => p e.1).map fun e => shiftLink i j e.2

/-- Used edges in and around a region. -/
def Region.edges : Region → List Link
  | cell h s n => pick (fun p => p = .star || p = .across h || p = .along s) 0 0 ++
      pick (fun p => p = .star || p = .across h) 1 0 ++
      pick (fun p => p = .star || p = .along n) 0 1 ++ pick (fun p => p = .star) 1 1 ++
      (chords h s n).map chord
  | west h => pick (fun p => p = .star || p = .across h || p = .west) 0 0 ++
      pick (fun p => p = .star) 0 1
  | east h => pick (fun p => p = .star || p = .across h || p = .east) 0 0 ++
      pick (fun p => p = .star) 0 1
  | south s => pick (fun p => p = .star || p = .along s || p = .south) 0 0 ++
      pick (fun p => p = .star) 1 0
  | north s => pick (fun p => p = .star || p = .along s || p = .north) 0 0 ++
      pick (fun p => p = .star) 1 0
  | corner r t => pick (fun p => p = .star || p = .corner r t) 0 0

/-- The vertices assigned to a region for the closed fan test. -/
def Region.inside : Region → List Node
  | cell h s n => [label 1, label 4, label 7, label 10] ++
      (if h then [label 5, label 11] else [label 0, label 6]) ++
      [if s then label 2 else label 3, if n then label 8 else label 9]
  | west h => [(0, 0, 3), (0, 1, 5), if h then (0, 0, 2) else (0, 1, 6)]
  | east h => [(0, 0, 1), (0, 1, 7), if h then (0, 1, 6) else (0, 0, 2)]
  | south s => [(1, 0, 5), (0, 0, 7), if s then (1, 0, 4) else (0, 0, 0)]
  | north s => [(0, 0, 1), (1, 0, 3), if s then (0, 0, 0) else (1, 0, 4)]
  | corner r t => [match r, t with
      | false, false => (0, 0, 5) | true, false => (0, 0, 7)
      | true, true => (0, 0, 1) | false, true => (0, 0, 3)]

/-- Boundary vertices of a region with their lists of neighbors on one side, counterclockwise. -/
def Region.border : Region → List (Node × List Node)
  | cell _ _ _ => []
  | west _ => [((0, 0, 4), [(0, 0, 5), (0, 0, 3), (0, 1, 5), (0, 1, 4)]),
      ((0, 1, 4), [(0, 0, 4), (0, 1, 5), (0, 1, 3)])]
  | east _ => [((0, 0, 0), [(0, 1, 0), (0, 1, 7), (0, 0, 1), (0, 0, 7)]),
      ((0, 1, 0), [(0, 1, 1), (0, 1, 7), (0, 0, 0)])]
  | south _ => [((0, 0, 6), [(1, 0, 6), (1, 0, 5), (0, 0, 7), (0, 0, 5)]),
      ((1, 0, 6), [(1, 0, 7), (1, 0, 5), (0, 0, 6)])]
  | north _ => [((0, 0, 2), [(0, 0, 3), (0, 0, 1), (1, 0, 3), (1, 0, 2)]),
      ((1, 0, 2), [(0, 0, 2), (1, 0, 3), (1, 0, 1)])]
  | corner false false => [((0, 0, 4), [(0, 0, 6), (0, 0, 5), (0, 0, 3)]),
      ((0, 0, 6), [(0, 0, 7), (0, 0, 5), (0, 0, 4)])]
  | corner true false => [((0, 0, 6), [(0, 0, 0), (0, 0, 7), (0, 0, 5)]),
      ((0, 0, 0), [(0, 0, 1), (0, 0, 7), (0, 0, 6)])]
  | corner true true => [((0, 0, 0), [(0, 0, 2), (0, 0, 1), (0, 0, 7)]),
      ((0, 0, 2), [(0, 0, 3), (0, 0, 1), (0, 0, 0)])]
  | corner false true => [((0, 0, 2), [(0, 0, 4), (0, 0, 3), (0, 0, 1)]),
      ((0, 0, 4), [(0, 0, 5), (0, 0, 3), (0, 0, 2)])]

/-- Two vertices are joined by an edge of the list. -/
def joined (l : List Link) (u v : Node) : Bool := decide ((u, v) ∈ l) || decide ((v, u) ∈ l)

/-- For a counterclockwise triangle translated by one column and one row, the test that no other
point of the sixteen stars in columns and rows `0, …, 3` lies in or on it. -/
def emptyTriangle (u v w : Node) : Bool :=
  let a := pos (shift 1 1 u)
  let b := pos (shift 1 1 v)
  let c := pos (shift 1 1 w)
  (List.range 4).all fun i => (List.range 4).all fun j => (List.range 8).all fun p =>
    let z := pos (i, j, p)
    left b a z || left c b z || left a c z || decide (z = a) || decide (z = b) || decide (z = c)

/-- Whether each consecutive pair in the list forms a counterclockwise triangle with `u` whose
sides occur in `l` and which passes `emptyTriangle`. -/
def fan (l : List Link) (u : Node) : List Node → Bool
  | v :: w :: r => joined l u v && joined l v w && joined l u w &&
      left (pos u) (pos v) (pos w) && emptyTriangle u v w && fan l u (w :: r)
  | _ => true

/-- Whether `v` is above `u` or lies to its right at the same height. -/
def upward (u v : Node) : Bool :=
  decide ((pos u).2 < (pos v).2 ∨ (pos u).2 = (pos v).2 ∧ (pos u).1 < (pos v).1)

/-- `v` comes before `w` in the counterclockwise order around `u` that starts on the right. -/
def before (u v w : Node) : Bool :=
  if upward u v = upward u w then left (pos u) (pos v) (pos w) else upward u v

/-- Insertion into a list sorted counterclockwise around `u`. -/
def insertAround (u v : Node) : List Node → List Node
  | [] => [v]
  | w :: r => if before u v w then v :: w :: r else w :: insertAround u v r

/-- The neighbors of `u`, counterclockwise. -/
def neighbors (l : List Link) (u : Node) : List Node :=
  l.foldr (fun e r => if e.1 = u then insertAround u e.2 r else
    if e.2 = u then insertAround u e.1 r else r) []

/-- Whether three entries of the list make successive strict left turns about `u` in cyclic
order. -/
def surrounds (u : Node) (l : List Node) : Bool :=
  l.any fun a => l.any fun b => left (pos u) (pos a) (pos b) &&
    l.any fun c => left (pos u) (pos b) (pos c) && left (pos u) (pos c) (pos a)

/-- Whether the nonempty neighbor list of `u` passes the cyclic fan test and surrounds `u`. -/
def closedFan (l : List Link) (u : Node) : Bool :=
  match neighbors l u with
  | [] => false
  | v :: r => fan l u (v :: (r ++ [v])) && surrounds u (v :: r)

/-- All regions. -/
def regions : List Region :=
  ([false, true].flatMap fun h => [false, true].flatMap fun s => [false, true].map fun n =>
    .cell h s n) ++ ([false, true].flatMap fun b => [.west b, .east b, .south b, .north b]) ++
    ([false, true].flatMap fun r => [false, true].map fun t => .corner r t)

/-- In every region, the interior vertices pass the closed fan test and the listed boundary
vertices pass the fan test with their specified neighbor lists. -/
theorem fans_eq : (regions.all fun r => (r.inside.all (closedFan r.edges)) &&
    r.border.all fun c => fan r.edges c.1 c.2) = true := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

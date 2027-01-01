/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
public import MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted

/-!
# Local pieces of a tiled drawing

A six-track bundle carries the two leads of a principal contact and
two leads on either side for its two neighboring private disks. Each
of the four or five incident bundles at an original switch contributes
four polygon vertices. The remaining two leads continue to neighboring
bundles around the polygon. A disk of degree one, two, or three joins
successive bundles by a central wire and one quadrilateral per gap.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Tiles

/-- Directed segment with integer endpoints. -/
abbrev Arc := Z × Z

/-- Each polygon is a cyclic list of leads starting at its corners.
The remaining wires run between boundary points. -/
structure Piece where
  polygons : List (List (List Z))
  loose : List (List Z)

/-- The distinct local shapes before quarter-turns. -/
inductive Shape
  | parallel | s4 | s5 | turn | elbow | bar | twin | d1 | d2 | d3 | blank
  deriving DecidableEq

open Shape

/-- Integer templates in the square of half-width 10000. The two
horizontal lanes on either side of a switch are centered at heights
5000 and -5000. The fifth lane, when present, exits north. -/
def piece : Shape → Piece
  | parallel =>
    ⟨[],
     [[(-10000, -7500), (0, -7500), (10000, -7500)],
      [(-10000, -6500), (0, -6500), (10000, -6500)],
      [(-10000, -5500), (0, -5500), (10000, -5500)],
      [(-10000, -4500), (0, -4500), (10000, -4500)],
      [(-10000, -3500), (0, -3500), (10000, -3500)],
      [(-10000, -2500), (0, -2500), (10000, -2500)],
      [(-10000, 2500), (0, 2500), (10000, 2500)],
      [(-10000, 3500), (0, 3500), (10000, 3500)],
      [(-10000, 4500), (0, 4500), (10000, 4500)],
      [(-10000, 5500), (0, 5500), (10000, 5500)],
      [(-10000, 6500), (0, 6500), (10000, 6500)],
      [(-10000, 7500), (0, 7500), (10000, 7500)]]⟩
  | s4 =>
    ⟨[[[(2431, -1580), (10000, -6500)],
       [(2541, -1398), (10000, -5500)],
       [(2645, -1190), (10000, -4500)],
       [(2737, -958), (10000, -3500)],
       [(2737, 958), (10000, 3500)],
       [(2645, 1190), (10000, 4500)],
       [(2541, 1398), (10000, 5500)],
       [(2431, 1580), (10000, 6500)],
       [(-2431, 1580), (-10000, 6500)],
       [(-2541, 1398), (-10000, 5500)],
       [(-2645, 1190), (-10000, 4500)],
       [(-2737, 958), (-10000, 3500)],
       [(-2737, -958), (-10000, -3500)],
       [(-2645, -1190), (-10000, -4500)],
       [(-2541, -1398), (-10000, -5500)],
       [(-2431, -1580), (-10000, -6500)]]],
     [[(10000, -2500), (9500, 0), (10000, 2500)],
      [(10000, 7500), (0, 7125), (-10000, 7500)],
      [(-10000, 2500), (-9500, 0), (-10000, -2500)],
      [(-10000, -7500), (0, -7125), (10000, -7500)]]⟩
  | s5 =>
    ⟨[[[(2431, -1580), (10000, -6500)],
       [(2541, -1398), (10000, -5500)],
       [(2645, -1190), (10000, -4500)],
       [(2737, -958), (10000, -3500)],
       [(2737, 958), (10000, 3500)],
       [(2645, 1190), (10000, 4500)],
       [(2541, 1398), (10000, 5500)],
       [(2431, 1580), (10000, 6500)],
       [(430, 2868), (1500, 10000)],
       [(145, 2896), (500, 10000)],
       [(-145, 2896), (-500, 10000)],
       [(-430, 2868), (-1500, 10000)],
       [(-2431, 1580), (-10000, 6500)],
       [(-2541, 1398), (-10000, 5500)],
       [(-2645, 1190), (-10000, 4500)],
       [(-2737, 958), (-10000, 3500)],
       [(-2737, -958), (-10000, -3500)],
       [(-2645, -1190), (-10000, -4500)],
       [(-2541, -1398), (-10000, -5500)],
       [(-2431, -1580), (-10000, -6500)]]],
     [[(10000, -2500), (9500, 0), (10000, 2500)],
      [(10000, 7500), (5937, 8312), (2500, 10000)],
      [(-2500, 10000), (-5938, 8312), (-10000, 7500)],
      [(-10000, 2500), (-9500, 0), (-10000, -2500)],
      [(-10000, -7500), (0, -7125), (10000, -7500)]]⟩
  | turn =>
    ⟨[],
     [[(10000, -2500), (-2500, -2500), (-2500, 10000)],
      [(10000, -1500), (-1500, -1500), (-1500, 10000)],
      [(10000, -500), (-500, -500), (-500, 10000)],
      [(10000, 500), (500, 500), (500, 10000)],
      [(10000, 1500), (1500, 1500), (1500, 10000)],
      [(10000, 2500), (2500, 2500), (2500, 10000)]]⟩
  | elbow =>
    ⟨[],
     [[(10000, -7500), (-7500, -7500), (-7500, 10000)],
      [(10000, -6500), (-6500, -6500), (-6500, 10000)],
      [(10000, -5500), (-5500, -5500), (-5500, 10000)],
      [(10000, -4500), (-4500, -4500), (-4500, 10000)],
      [(10000, -3500), (-3500, -3500), (-3500, 10000)],
      [(10000, -2500), (-2500, -2500), (-2500, 10000)],
      [(10000, 2500), (2500, 2500), (2500, 10000)],
      [(10000, 3500), (3500, 3500), (3500, 10000)],
      [(10000, 4500), (4500, 4500), (4500, 10000)],
      [(10000, 5500), (5500, 5500), (5500, 10000)],
      [(10000, 6500), (6500, 6500), (6500, 10000)],
      [(10000, 7500), (7500, 7500), (7500, 10000)]]⟩
  | bar =>
    ⟨[],
     [[(10000, -2500), (0, -2500), (-10000, -2500)],
      [(10000, -1500), (0, -1500), (-10000, -1500)],
      [(10000, -500), (0, -500), (-10000, -500)],
      [(10000, 500), (0, 500), (-10000, 500)],
      [(10000, 1500), (0, 1500), (-10000, 1500)],
      [(10000, 2500), (0, 2500), (-10000, 2500)]]⟩
  | twin =>
    ⟨[[[(500, -3500), (10000, -3500)],
       [(500, -2500), (10000, -2500)],
       [(-500, -2500), (-10000, -2500)],
       [(-500, -3500), (-10000, -3500)]],
      [[(500, 6500), (10000, 6500)],
       [(500, 7500), (10000, 7500)],
       [(-500, 7500), (-10000, 7500)],
       [(-500, 6500), (-10000, 6500)]],
      [[(-500, -6500), (-10000, -6500)],
       [(-500, -7500), (-10000, -7500)],
       [(500, -7500), (10000, -7500)],
       [(500, -6500), (10000, -6500)]],
      [[(-500, 3500), (-10000, 3500)],
       [(-500, 2500), (-10000, 2500)],
       [(500, 2500), (10000, 2500)],
       [(500, 3500), (10000, 3500)]]],
     [[(10000, -4500), (0, -4500), (-10000, -4500)],
      [(10000, 5500), (0, 5500), (-10000, 5500)],
      [(-10000, -5500), (0, -5500), (10000, -5500)],
      [(-10000, 4500), (0, 4500), (10000, 4500)]]⟩
  | d1 =>
    ⟨[[[(500, -1000), (1500, -1000), (2500, -1000), (2500, 10000)],
       [(500, 1000), (1500, 1000), (1500, 10000)],
       [(-500, 1000), (-1500, 1000), (-1500, 10000)],
       [(-500, -1000), (-2500, -1000), (-2500, 10000)]]],
     [[(500, 10000), (500, 3000), (-500, 3000), (-500, 10000)]]⟩
  | d2 =>
    ⟨[[[(500, 1500), (10000, 1500)],
       [(500, 2500), (10000, 2500)],
       [(-500, 2500), (-10000, 2500)],
       [(-500, 1500), (-10000, 1500)]],
      [[(-500, -1500), (-10000, -1500)],
       [(-500, -2500), (-10000, -2500)],
       [(500, -2500), (10000, -2500)],
       [(500, -1500), (10000, -1500)]]],
     [[(10000, 500), (0, 500), (-10000, 500)],
      [(-10000, -500), (0, -500), (10000, -500)]]⟩
  | d3 =>
    ⟨[[[(1500, 2500), (1500, 10000)],
       [(2500, 1500), (10000, 1500)],
       [(3500, 2500), (10000, 2500)],
       [(2500, 3500), (2500, 10000)]],
      [[(-2500, 1500), (-10000, 1500)],
       [(-1500, 2500), (-1500, 10000)],
       [(-2500, 3500), (-2500, 10000)],
       [(-3500, 2500), (-10000, 2500)]],
      [[(-500, -1500), (-10000, -1500)],
       [(-500, -2500), (-10000, -2500)],
       [(500, -2500), (10000, -2500)],
       [(500, -1500), (10000, -1500)]]],
     [[(10000, 500), (500, 500), (500, 10000)],
      [(-500, 10000), (-500, 500), (-10000, 500)],
      [(-10000, -500), (0, -500), (10000, -500)]]⟩
  | blank =>
    ⟨[],
     []⟩

/-- Indexing of a square by quarter-turns counterclockwise. -/
inductive Spin
  | east | north | west | south
  deriving DecidableEq

open Spin

/-- Rotate an integer point about the center. -/
def rot (r : Spin) (p : Z) : Z :=
  match r with
  | east => p
  | north => (-p.2, p.1)
  | west => (-p.1, -p.2)
  | south => (p.2, -p.1)

/-- A local template and its orientation. -/
abbrev Glyph := Shape × Spin

/-- Rotate all points of a template. -/
def tile (g : Glyph) : Piece :=
  let f := List.map (rot g.2)
  ⟨(piece g.1).polygons.map (List.map f), (piece g.1).loose.map f⟩

/-- The vertices of a switch polygon in cyclic order. -/
def corners (p : List (List Z)) := p.map (fun l => l.headD (0, 0))

/-- Directed edges of a polygon. -/
def ring (p : List (List Z)) :=
  Cslib.Algorithms.Lean.Geometry.SurfaceMesh.directedEdgesOfFace (corners p)

/-- Compulsory wire paths including the leads at polygon vertices. -/
def cables (t : Piece) := t.polygons.flatten ++ t.loose

/-- All directed segments of the template. -/
def arcs (t : Piece) : List Arc :=
  t.polygons.flatMap ring ++ (cables t).flatMap fun l => l.zip l.tail

/-- Determinant of the ray along an arc with that to a third point. -/
def side (e : Arc) (p : Z) : ℤ :=
  MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted.cross e.1 e.2 p

/-- The second segment is strictly on one side of the first line. -/
def misses (a b : Arc) : Bool := decide (0 < side a b.1 * side a b.2)

/-- Incident segments are allowed. For others test for an axis gap or
a strict separation by one of the two lines. -/
def checkPair (a b : Arc) : Bool :=
  let gap := fun x y z w : ℤ => decide (max x y < min z w ∨ max z w < min x y)
  gap a.1.1 a.2.1 b.1.1 b.2.1 || gap a.1.2 a.2.2 b.1.2 b.2.2 ||
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2 || misses a b || misses b a

/-- Test all unordered pairs of different list positions. -/
def clear : List Arc → Bool
  | [] => true
  | e :: l => l.all (checkPair e) && clear l

/-- Both endpoints are in the square and at least one lies strictly inside. -/
def fits (e : Arc) : Bool :=
  let r := fun p : Z => max |p.1| |p.2|
  decide (r e.1 ≤ 10000 ∧ r e.2 ≤ 10000 ∧ (r e.1 < 10000 ∨ r e.2 < 10000))

/-- Check each directed side against the other vertices and require
the first step of each lead to be outside at least one incident side. -/
def convex (p : List (List Z)) : Bool :=
  decide (4 ≤ p.length ∧ p.length % 2 = 0) &&
  (ring p).all (fun e => (corners p).all fun q =>
    q == e.1 || q == e.2 || decide (0 < side e q)) &&
  p.all fun l => (ring p).any fun e =>
    (l.headD (0, 0) == e.1 || l.headD (0, 0) == e.2) && decide (side e (l[1]?.getD (0, 0)) < 0)

/-- The finite geometry checks within one square. -/
def geometry (p : Piece) : Bool :=
  (cables p).all (fun l => decide (2 ≤ l.length)) &&
    decide (cables p).flatten.Nodup && (arcs p).all fits &&
    p.polygons.all convex && clear (arcs p)

/-- Number of bundles exposed at each side before rotation. -/
def count : Shape → Spin → ℕ
  | s4, east | s4, west | s5, east | s5, west | twin, east | twin, west => 2
  | parallel, east | parallel, west => 2
  | elbow, east | elbow, north => 2
  | turn, east | turn, north | bar, east | bar, west => 1
  | d1, north | d2, east | d2, west | d3, east | d3, north | d3, west | s5, north => 1
  | _, _ => 0

/-- Six tracks for each bundle, at offsets ±500, ±1500 and ±2500. -/
def holes (g : Glyph) : List Z :=
  [east, north, west, south].flatMap fun r =>
    let ys : List ℤ := match count g.1 r with
      | 0 => []
      | 1 => [0]
      | _ => [-5000, 5000]
    ys.flatMap fun y => ([-2500, -1500, -500, 500, 1500, 2500] : List ℤ).map fun i =>
      rot g.2 (rot r (10000, y + i))

/-- The exposed wire ends, counting a polygon lead only at its outer end. -/
def ends (p : Piece) : List Z :=
  (cables p).map (fun l => l.getLastD (0, 0)) ++ p.loose.map (fun l => l.headD (0, 0))

/-- Check the square, the positions of the terminals, and that each
vertex on the boundary is one of these terminals. -/
def check (g : Glyph) : Bool :=
  let p := tile g
  geometry p && (ends p).all (holes g).contains && (holes g).all (ends p).contains &&
    (cables p).flatten.all fun x =>
      decide (max |x.1| |x.2| < 10000) || (ends p).contains x

private theorem parallel_ok (r : Spin) : check (parallel, r) = true := by
  cases r <;> decide +kernel

private theorem s4_ok (r : Spin) : check (s4, r) = true := by
  cases r <;> decide +kernel

private theorem s5_ok (r : Spin) : check (s5, r) = true := by
  cases r <;> decide +kernel

private theorem turn_ok (r : Spin) : check (turn, r) = true := by
  cases r <;> decide +kernel

private theorem elbow_ok (r : Spin) : check (elbow, r) = true := by
  cases r <;> decide +kernel

private theorem bar_ok (r : Spin) : check (bar, r) = true := by
  cases r <;> decide +kernel

private theorem twin_ok (r : Spin) : check (twin, r) = true := by
  cases r <;> decide +kernel

private theorem d1_ok (r : Spin) : check (d1, r) = true := by
  cases r <;> decide +kernel

private theorem d2_ok (r : Spin) : check (d2, r) = true := by
  cases r <;> decide +kernel

private theorem d3_ok (r : Spin) : check (d3, r) = true := by
  cases r <;> decide +kernel

private theorem blank_ok (r : Spin) : check (blank, r) = true := by
  cases r <;> decide +kernel

/-- Every shape in each of the four orientations passes the geometry
and terminal checks. -/
theorem checked (g : Glyph) : check g = true := by
  obtain ⟨k, r⟩ := g
  cases k
  · exact parallel_ok r
  · exact s4_ok r
  · exact s5_ok r
  · exact turn_ok r
  · exact elbow_ok r
  · exact bar_ok r
  · exact twin_ok r
  · exact d1_ok r
  · exact d2_ok r
  · exact d3_ok r
  · exact blank_ok r

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Tiles

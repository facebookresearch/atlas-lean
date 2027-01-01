/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Cells
public import MathlibExt.Geometry.SteinerRatio.Arithmetic
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Medial

/-!
# Integer layouts for arrays of switches

The layout records a site and its neighbors in the same coordinate
system. Thus the coordinates of an edge crossing the boundary of a
tile are available at both ends. Tiles are selected by the two mask
bits and the four boundary flags. The origin is reserved for the end
of a wire extended outside the array.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

/-- A site on the integer grid. -/
abbrev Z := ℤ × ℤ

export MathlibExt.Geometry.SteinerRatio (det)

/-- The other neighbors in addition to the distinguished wire neighbor.
A bend has another wire neighbor. A polygon corner has two adjacent
corners, one of which is used by the path. -/
inductive Other
  | terminal
  | bend (a : Z)
  | corner (a b : Z)
  deriving DecidableEq

/-- A site with a distinguished wire neighbor and up to two other neighbors. -/
structure Site where
  pos : Z
  wire : Z
  other : Other
  deriving DecidableEq

/-- Translate the site and all neighbors. In a local table, equality of
the wire neighbor with the site itself marks the connection to the
external origin, which stays at the origin. -/
def place (v : Z) (s : Site) : Site :=
  ⟨v + s.pos, if s.wire = s.pos then (0, 0) else v + s.wire, match s.other with
    | .terminal => .terminal
    | .bend a => .bend (v + a)
    | .corner a b => .corner (v + a) (v + b)⟩

/-- The two local mask bits and the boundary flags in west, east, north,
south order. Opposite flags can both be set. -/
structure Mode where
  pos : Bool
  neg : Bool
  west : Bool
  east : Bool
  north : Bool
  south : Bool
  deriving DecidableEq

/-- Tile spacing, offset of the attachment in the northwest tile, and
the finite table of local site lists. Rows run downwards. -/
structure Table where
  width : ℕ
  height : ℕ
  attach : Z
  sites : Mode → List Site

/-- Read the two mask bits of a cell and test which sides are exposed. -/
def mode (m n : ℕ) (b : List Bool) (i j : ℕ) : Mode :=
  ⟨b.getD (i * (2 * n) + 2 * j) false, b.getD (i * (2 * n) + (2 * j + 1)) false,
    decide (j = 0), decide (j + 1 = n), decide (i = 0), decide (i + 1 = m)⟩

/-- A scale parameter for the width and height of the entire array. -/
def extent (t : Table) (m n : ℕ) := (t.width + t.height + 1) * (m + n + 1)

/-- Translate the array to the right of the external root. -/
def shift (t : Table) (m n i j : ℕ) : Z :=
  (4 * (extent t m n : ℤ) + (j : ℤ) * t.width, -((i : ℤ) * t.height))

/-- All nonroot sites in row-major order. -/
def array (t : Table) (m n : ℕ) (b : List Bool) : List Site :=
  (List.range m).flatMap fun i => (List.range n).flatMap fun j =>
    (t.sites (mode m n b i j)).map (place (shift t m n i j))

/-- The extra terminal and its sole neighbor. -/
def root (t : Table) (m n : ℕ) : Site :=
  ⟨(0, 0), shift t m n 0 0 + t.attach, .terminal⟩

/-- A drawing records the root separately for computing the anchor
threshold. The parameter `bound` is used for the perturbation scales. -/
structure Drawing where
  bound : ℕ
  start : Site
  rest : List Site

/-- Translate and join the tables and add the external root. -/
def draw (t : Table) (m n : ℕ) (b : List Bool) : Drawing :=
  ⟨1000 * (extent t m n + 1), root t m n, array t m n b⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

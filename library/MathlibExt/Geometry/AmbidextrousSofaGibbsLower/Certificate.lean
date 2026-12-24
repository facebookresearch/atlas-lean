/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int

/-!
# Integer certificates for an ambidextrous sofa

A certificate describes a symmetric polygon and a sequence of poses in the unit corridor.
-/

@[expose] public section

namespace MovingSofa.GibbsCertificate

/-- Units per corridor width in both coordinate tables. -/
def scale : ℤ := 1000000000

/-- Common lower bound on the norm of a rotation vector along any certified chord. -/
def floorNorm : ℤ := 999999700

/-- A vertical trapezoid centered on the real axis, given by two abscissas and half-heights. -/
structure Cell where
  /-- Left abscissa. -/
  x : ℤ
  /-- Half-height at the left endpoint. -/
  a : ℤ
  /-- Right abscissa. -/
  y : ℤ
  /-- Half-height at the right endpoint. -/
  b : ℤ

/-- A tree of adjacent trapezoids with an enclosing trapezoid at each fork. -/
inductive Mesh where
  /-- One trapezoid belonging to the polygon. -/
  | leaf (cell : Cell)
  /-- An enclosure of two adjoining submeshes. -/
  | node (box : Cell) (left right : Mesh)

/-- The outer trapezoid of a subtree. -/
def Mesh.bounds : Mesh → Cell
  | .leaf s | .node s .. => s

/-- A raw rotation and shift, both divided by the rotation norm before the unit vertical offset. -/
structure Row where
  /-- Real rotation coefficient. -/
  c : ℤ
  /-- Imaginary rotation coefficient. -/
  s : ℤ
  /-- Real shift numerator. -/
  x : ℤ
  /-- Negated imaginary shift numerator: the applied vertical translation is `1 - y / n`,
  where `n` is the rotation norm. -/
  y : ℤ

/-- Coefficients of an affine wall inequality in integer coordinates. -/
structure Form where
  /-- Horizontal coefficient. -/
  a : ℤ
  /-- Vertical coefficient in the reflected coordinates. -/
  b : ℤ
  /-- Constant term. -/
  d : ℤ

/-- Test the lower bound for an affine form at the two vertical sides. -/
def Cell.test (s : Cell) (f : Form) : Bool :=
  abs f.b * s.a ≤ f.a * s.x + f.d && abs f.b * s.b ≤ f.a * s.y + f.d

/-- The form for the outer vertical wall. -/
def outerX (r : Row) : Form := ⟨-r.c, -r.s, (floorNorm - r.x) * scale⟩
/-- The form for the outer horizontal wall. -/
def outerY (r : Row) : Form := ⟨r.s, -r.c, (floorNorm - r.y) * scale⟩
/-- Combine the two inner wall coordinates with the specified weights. -/
def inner (r : Row) (u v : ℤ) : Form :=
  ⟨u * r.c - v * r.s, u * r.s + v * r.c, (u * r.x + v * r.y) * scale⟩

/-- A candidate separating normal at a lower vertex of the trapezoid. -/
def normal (r : Row) (x h : ℤ) : ℤ × ℤ :=
  (r.s * x + r.c * h - r.y * scale, r.c * x - r.s * h + r.x * scale)

/-- Test one common separating normal for the two endpoint poses. -/
def separates (s : Cell) (r t : Row) (v : ℤ × ℤ) : Bool :=
  0 ≤ v.1 && 0 ≤ v.2 && 0 < v.1 + v.2 &&
    s.test (inner r v.1 v.2) && s.test (inner t v.1 v.2)

/-- Test both outer walls and separation from the open forbidden quadrant along one chord. -/
def Cell.fits (s : Cell) (r t : Row) : Bool :=
  s.test (outerX r) && s.test (outerY r) && s.test (outerX t) && s.test (outerY t) &&
    [(1, 0), (0, 1), normal r s.x s.a, normal r s.y s.b,
      normal t s.x s.a, normal t s.y s.b].any (separates s r t)

/-- Accept an enclosing trapezoid or test its two children. -/
def Mesh.fits (r t : Row) : Mesh → Bool
  | .leaf s => s.fits r t
  | .node s l m => s.fits r t || (l.fits r t && m.fits r t)

/-- Test the common lower norm bound by projection onto the sum of the endpoint vectors. -/
def directions (r t : Row) : Bool :=
  let u := r.c + t.c
  let v := r.s + t.s
  let a := u * r.c + v * r.s
  let b := u * t.c + v * t.s
  let q := u * u + v * v
  0 < q && 0 ≤ a && 0 ≤ b && floorNorm ^ 2 * q ≤ a ^ 2 && floorNorm ^ 2 * q ≤ b ^ 2

/-- Test all the chords in an ordered list of poses starting at `r`. -/
def walkTest (g : Mesh) (r : Row) : List Row → Bool
  | [] => true
  | t :: ts => directions r t && g.fits r t && walkTest g t ts

/-- The interior rows and their checked corridor inequalities between two specified endpoints. -/
structure Span (g : Mesh) (start stop : Row) where
  /-- Intermediate poses, in traversal order. -/
  interior : List Row
  /-- Every chord, including the one ending at `stop`, passes the integer tests. -/
  checked : walkTest g start (interior ++ [stop]) = true

end MovingSofa.GibbsCertificate

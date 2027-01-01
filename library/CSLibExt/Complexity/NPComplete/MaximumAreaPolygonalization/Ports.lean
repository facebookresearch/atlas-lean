/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Frame
public import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Mask

/-!
# Ports and integer coordinates

Each incidence of an edge with a site gives a port. Consecutive sites
of a path use the two ports facing one another. At a corner the two
alternative ports have different offsets so that either can serve as
an endpoint of a traversal starting at the wire port.

The moment shifts use a linear index of the original grid point and
three consecutive indices for its ports. The power factors clear the
denominators before the coordinates are encoded.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

/-- Multiply both coordinates by an integer. -/
abbrev mul (a : ℤ) (x : Z) : Z := PartitionIntoFourCyclesPlanar.stretch a x

/-- The grid index using twice the bound as the row stride. -/
def index (b : ℕ) (x : Z) : ℤ := 2 * (b : ℤ) * x.1 + x.2

/-- A displacement on the moment curve. -/
abbrev moment (i : ℤ) : Z := FlipDistancePointSetTriangulation.Hardness.parabola i

/-- First perturbation at scale `b ^ 40`. -/
def coarse (b : ℕ) (x : Z) : Z := mul ((b : ℤ) ^ 40) x + moment (index b x)

/-- The common parameter for the port offsets, second perturbation,
and twin separation. -/
def scale (b : ℕ) : ℤ := (b : ℤ) ^ 50

/-- An incidence stores its number within the site, direction, offset
from the site, and the requested sign of the tilt determinant. -/
structure Port where
  slot : ℤ
  ray : Z
  offset : Z
  sign : ℤ
  deriving DecidableEq

/-- Choose the sign opposite to the indicated determinant when nonzero. -/
def opposite (d : ℤ) : ℤ := if d > 0 then -1 else 1

/-- Ports of a site after the first perturbation. At a three-way
junction the two optional offsets are `2U + v` and `U + 2v`, with
`U` a positive multiple of the first optional direction. -/
def ports (b : ℕ) (s : Site) : List Port :=
  let d := fun x => coarse b x - coarse b s.pos
  let r := d s.wire
  match s.other with
  | .terminal => [⟨0, r, (0, 0), -1⟩]
  | .bend a =>
    let u := d a
    [⟨0, r, (0, 0), opposite (det r u)⟩, ⟨1, u, u - r, opposite (det u r)⟩]
  | .corner a b' =>
    let u := d a
    let v := d b'
    let U := mul (2 * |det r v| + 1) u
    let l := mul 2 U + v
    let t := U + mul 2 v
    [⟨0, r, (0, 0), opposite (det r l)⟩,
     ⟨1, u, l, opposite (det u v)⟩, ⟨2, v, t, opposite (det v u)⟩]

/-- Divide `n ^ 10` by the absolute coordinate and apply the coordinate's sign.
The quotient at zero uses the total integer division convention. -/
def rounded (n a : ℤ) : ℤ :=
  if a < 0 then -(n ^ 10 / (-a)) else n ^ 10 / a

/-- An axial adjustment of the direction, using the first coordinate
unless it is zero. -/
def tilt (n : ℤ) (p : Port) : Z :=
  if p.ray.1 = 0 then (p.sign * rounded n p.ray.2, 0)
  else (0, -p.sign * rounded n p.ray.1)

/-- The lower-indexed twin, with the offset and a second moment perturbation. -/
def center (b : ℕ) (x : Z) (p : Port) : Z :=
  let n := scale b
  mul (n ^ 700) (coarse b x) + mul (n ^ 640) p.offset +
    mul (n ^ 500) (moment (3 * index b x + p.slot))

/-- The displacement to the other twin. At the origin use only the tilt. -/
def delta (n : ℤ) (x : Z) (p : Port) : Z :=
  let t := mul (n ^ 70) (tilt n p)
  if x = (0, 0) then t else mul (n ^ 100) p.ray + t

/-- List both points of each port in slot order. -/
def points (b : ℕ) (s : Site) : List Z :=
  (ports b s).flatMap fun p =>
    let a := center b s.pos p
    [a, a + delta (scale b) s.pos p]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

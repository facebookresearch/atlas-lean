/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Ports
public import MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted

/-!
# Encoding a scaled drawing

The origin and its vertical companion form the base of the small
pocket. The threshold uses denominator two, so the numerator gives
the threshold on absolute doubled area directly.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

open MinimumAreaPolygonalization (MinimumAreaPolygonalizationInstance)

/-- Horizontal coordinate of both anchors after clearing denominators. -/
def far (b : ℕ) : ℤ := (scale b) ^ 1700

/-- Vertical step at the origin, computed from the first component of
the direction to the attachment site. -/
def rise (d : Drawing) : ℤ :=
  let n := scale d.bound
  n ^ 70 * rounded n (coarse d.bound d.start.wire).1

/-- Deficit allowance of `2g - 1` units for `g` sites including the root. -/
def budget (d : Drawing) : ℤ :=
  (2 * (d.rest.length : ℤ) + 1) * scale d.bound ^ 780

/-- Two anchors, the two base points, and then all ordinary pairs. -/
def vertices (d : Drawing) : List Z :=
  let m := far d.bound
  [(m, -m), (m, m), (0, rise d), (0, 0)] ++ d.rest.flatMap (points d.bound)

/-- Signed integers are encoded by their nonnegative parts. -/
def parts (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

/-- Encode the vertices and the rational area threshold for a drawing. -/
def instanceOf (d : Drawing) : MinimumAreaPolygonalizationInstance :=
  let m := far d.bound
  ((vertices d).map fun x => (parts x.1, parts x.2),
    parts (2 * m ^ 2 + m * rise d - budget d), 2)

/-- Bitstring of a tiled rectangle, given the dimensions and mask separately. -/
def emit (t : Table) (m n : ℕ) (b : List Bool) : List Bool :=
  MetaMathlibExt.BitstringEncoding.bitEncode (instanceOf (draw t m n b))

/-- Coordinatewise bound in the integer grid. -/
def Box (r : ℤ) (z : Z) : Prop := |z.1| ≤ r ∧ |z.2| ≤ r

/-- Signed doubled area of three integer points, using the integer cross product. -/
abbrev tri := MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted.cross

/-- The integer cross product of three points is the determinant of the two displacements
from the first point. -/
theorem tri_eq_det (x y z : Z) : tri x y z = det (y - x) (z - x) := rfl

/-- A port together with its original site. -/
structure Mark where
  x : Z
  p : Port

/-- The second perturbation index. -/
def tag (b : ℕ) (a : Mark) : ℤ := 3 * index b a.x + a.p.slot

/-- A mark satisfying the site, ray, and offset bounds, with slot
between zero and two inclusive and sign of absolute value one. -/
def Small (b : ℕ) (a : Mark) : Prop :=
  Box (b : ℤ) a.x ∧ Box (scale b) a.p.ray ∧ Box (scale b ^ 4) a.p.offset ∧
    0 ≤ a.p.slot ∧ a.p.slot ≤ 2 ∧ |a.p.sign| = 1

/-- Select either of the two scaled points at a port. -/
def twin (b : ℕ) (a : Mark) (i : Bool) : Z :=
  let x := center b a.x a.p
  if i then x + delta (scale b) a.x a.p else x

/-- Determinant of a pair with one point at a second port. -/
def charge (b : ℕ) (a c : Mark) (i : Bool) :=
  tri (twin b a false) (twin b a true) (twin b c i)

/-- The coarse vector from the first site to the second. -/
def direction (b : ℕ) (a c : Mark) := coarse b c.x - coarse b a.x

/-- Determinant bounds needed from the two moment shifts and rounded
tilt. The parameters are the original grid bound and the common scale.
The root direction omits the leading vector in its twin displacement,
so the offset and misalignment bounds only concern nonroot sites. -/
structure Estimates (b : ℕ) (n : ℤ) : Prop where
  coarseBound : ∀ x, Box (b : ℤ) x → Box (n / 10) (coarse b x)
  coarseTurn : ∀ x y z, Box (b : ℤ) x → Box (b : ℤ) y → Box (b : ℤ) z →
    index b x ≠ index b y → index b y ≠ index b z → index b z ≠ index b x →
    let d := tri (coarse b x) (coarse b y) (coarse b z)
    d ≠ 0 ∧ (tri x y z ≠ 0 → 0 < tri x y z * d)
  close : ∀ a, Small b a → ∀ i, Box (n ^ 645) (twin b a i - mul (n ^ 700) (coarse b a.x))
  triple : ∀ a c d, Small b a → Small b c → Small b d →
    tag b a ≠ tag b c → tag b c ≠ tag b d → tag b d ≠ tag b a →
    ∀ i j k, n ^ 999 ≤ |tri (twin b a i) (twin b c j) (twin b d k)|
  same : ∀ a c, Small b a → Small b c → a.x ≠ (0, 0) → a.x = c.x →
    ∀ i, |charge b a c i - n ^ 740 * det a.p.ray (c.p.offset - a.p.offset)| ≤ n ^ 735
  aligned : ∀ a c, Small b a → Small b c → a.p.ray ≠ (0, 0) → a.p.ray = direction b a c →
    ∀ i, |charge b a c i - a.p.sign * n ^ 780| ≤ n ^ 775
  missed : ∀ a c, Small b a → Small b c → a.x ≠ (0, 0) →
    det a.p.ray (direction b a c) ≠ 0 → ∀ i, n ^ 799 ≤ |charge b a c i|

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

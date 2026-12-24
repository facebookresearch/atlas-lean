/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Projection

/-!
# Isogonal conjugation in a triangle
-/

open scoped Affine EuclideanGeometry

namespace Affine.Triangle

/-- **Isogonal conjugate of an interior point.** Let $ABC$ be a nondegenerate triangle in a
two-dimensional real Euclidean affine space. Let $P$ be an interior point, meaning that its
three barycentric coordinates are positive and sum to one. At each vertex take the line through
that vertex in the direction of the sum of the two unit vectors towards the other vertices.
These lines are the internal angle bisectors.

Reflect the lines $AP$, $BP$ and $CP$ in the respective bisectors. Their intersection consists
of a single point $P^*$, the isogonal conjugate of $P$. It is the unique interior point satisfying
the following equalities of unoriented angles in $[0,\pi]$:

$$
\angle BAP^* = \angle PAC, \qquad \angle CBP^* = \angle PBA, \qquad
\angle ACP^* = \angle PCB.
$$

The same statements hold with $P$ and $P^*$ interchanged.

Source: [Kiran S. Kedlaya, *Geometry Unbound* (17 January 2006, §7.5, Fact 7.5.1,
p. 61)][kedlaya2006geometry] (not read; unverified) states existence for interior points. The
display before that fact in §7.5 differs from the cyclic equalities here. The fact does not assert
uniqueness or involutivity.

Source: [Roger A. Johnson, *Modern Geometry* (Houghton Mifflin, 1929, §§231–234,
pp. 153–155)][johnson1929modern] (not read; unverified).

Source: [Paul Yiu, *Introduction to the Geometry of the Triangle* (Florida Atlantic University,
version 13.0411, April 2013, §5.1, pp. 61–62)][yiu2013triangle] (not read; unverified).

Source: Supplementary only: Wikipedia, *Isogonal conjugate*,
<https://en.wikipedia.org/w/index.php?title=Isogonal_conjugate&oldid=1358482870>
(revision 1358482870) (not read; unverified). -/
public theorem_wanted isogonal_conjugate_exists
    {V P : Type*} [instV : NormedAddCommGroup V] [instIP : InnerProductSpace ℝ V]
    [instP : MetricSpace P] [instT : NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (t : Triangle ℝ P) (p : P) (hp : p ∈ t.interior) :
    let reflectedLine (x : P) (i : Fin 3) : Set P :=
      let a := t.points i
      let d := NormedSpace.normalize (t.points (i + 1) -ᵥ a) +
        NormedSpace.normalize (t.points (i + 2) -ᵥ a)
      EuclideanGeometry.reflection line[ℝ, a, d +ᵥ a] '' (line[ℝ, a, x] : Set P)
    let angles (x y : P) : Prop := ∀ i : Fin 3,
      ∠ (t.points (i + 1)) (t.points i) y = ∠ x (t.points i) (t.points (i + 2))
    let isConjugate (x y : P) : Prop :=
      (⋂ i : Fin 3, reflectedLine x i) = {y} ∧ y ∈ t.interior ∧ angles x y ∧
        ∀ z ∈ t.interior, angles x z → z = y
    ∃ q : P, isConjugate p q ∧ isConjugate q p

end Affine.Triangle

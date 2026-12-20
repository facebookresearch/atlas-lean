/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import WantedExt.Geometry.SmallTrianglesUnitDiskWanted

/-! # Monochromatic triangles of prescribed area and directions -/

public section

open EuclideanGeometry
open scoped Affine

namespace MathlibExt.Geometry.MonochromaticTrianglesPrescribedAreaWanted

/-- **Graham's monochromatic triangles of prescribed area and directions.** The page credits the
following statement to R. L. Graham (*On partitions of* $E^n$, Theorem 4, p. 96, case $n = 2$;
not read; unverified), in wording that follows its restatement by V. Kovač (*Coloring and density
theorems for configurations of a given volume*, §1.1, pp. 3–4 in arXiv:2309.09973v3; not read;
unverified). In every finite colouring of the Euclidean plane there is one colour class $C$ with
the following property. Given any area $A > 0$ and any two nonparallel lines, there is a triangle
of area $A$ with all three vertices in $C$ and with two sides parallel to the respective lines.
In the case of perpendicular lines these sides are the legs of a right triangle.

In this statement the plane is `EuclideanSpace ℝ (Fin 2)`; a finite colouring is a map `χ` to
`Fin n`, whose colour classes are its fibres. A line is `line[ℝ, p, q]` for distinct points `p`
and `q`, and `∥` is `AffineSubspace.Parallel`, under which a line is parallel to itself. The area
is `MathlibExt.Geometry.SmallTrianglesUnitDiskWanted.triangleArea`, the ordinary unsigned area,
so a triangle of positive area has three non-collinear vertices. Two sides of a triangle share a
vertex, here `x`, with the side `xy` parallel to the first line and the side `xz` parallel to the
second. Two lines are perpendicular when their direction vectors `q₁ - p₁` and `q₂ - p₂` are
orthogonal, and the legs of a right triangle meet at its right angle, `∠ y x z = π / 2`.

Source: [R. L. Graham, *On partitions of Eⁿ* (Theorem 4, p. 96, case n = 2)][graham1980partitions]
(not read; unverified).

Source: [V. Kovač, *Coloring and density theorems for configurations of a given volume* (§1.1,
pp. 3–4 in arXiv:2309.09973v3)][kovac2026coloring] (not read; unverified). -/
public theorem_wanted exists_monochromatic_triangle_of_area :
    ∀ (n : ℕ) (χ : EuclideanSpace ℝ (Fin 2) → Fin n), ∃ i : Fin n, ∀ A : ℝ, 0 < A →
      ∀ p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2), p₁ ≠ q₁ → p₂ ≠ q₂ →
        ¬ line[ℝ, p₁, q₁] ∥ line[ℝ, p₂, q₂] →
        ∃ x y z : EuclideanSpace ℝ (Fin 2), χ x = i ∧ χ y = i ∧ χ z = i ∧
          SmallTrianglesUnitDiskWanted.triangleArea x y z = A ∧
          line[ℝ, x, y] ∥ line[ℝ, p₁, q₁] ∧ line[ℝ, x, z] ∥ line[ℝ, p₂, q₂] ∧
          (inner ℝ (q₁ - p₁) (q₂ - p₂) = 0 → ∠ y x z = Real.pi / 2)

end MathlibExt.Geometry.MonochromaticTrianglesPrescribedAreaWanted

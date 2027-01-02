/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Jordan-measurable colourings of the plane

A finite colouring of the Euclidean plane with $n$ colours partitions the plane into its colour
classes, some of which may be empty. The colouring is Jordan-measurable if the boundary of each
colour class has two-dimensional Lebesgue measure zero.

## Main definitions

* `MathlibExt.Geometry.IsJordanMeasurableColouring`: a colouring of the plane with finitely many
  colours is Jordan-measurable.

## Implementation notes

The plane is `EuclideanSpace ℝ (Fin 2)` and a finite colouring with $n$ colours is a map
`EuclideanSpace ℝ (Fin 2) → Fin n`, as in main's module
`MathlibExt/Geometry/MonochromaticRectanglesAllAreas.lean`; the colour class of `i` is the preimage
`χ ⁻¹' {i}`, which may be empty (its boundary is then empty).
The boundary of a set is its topological boundary `frontier`, the closure minus the interior, and
two-dimensional Lebesgue measure is `MeasureTheory.volume` on `EuclideanSpace ℝ (Fin 2)`, which
the coordinate map `WithLp.ofLp` to `Fin 2 → ℝ` carries to Lebesgue measure
(`PiLp.volume_preserving_ofLp`).

Main's `MeasureTheory.IsJordanMeasurable` (a bounded set whose boundary is Lebesgue-null) is not
used: colour classes are in general unbounded, such as the two half-planes of a colouring by a
line, and the condition here is only that each boundary is null.

## References

* [V. Kovač, *Coloring and density theorems for configurations of a given volume*
  (§1, p. 2 in arXiv:2309.09973v3)][kovac2026coloring] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Geometry

/-- **Jordan-measurable colouring of the plane.** A finite colouring of the Euclidean plane with $n$
colours assigns one of $n$ colours to each point, so that the plane is partitioned into the $n$
colour classes, the sets of points of a given colour, some of which may be empty. The colouring is
Jordan-measurable if the boundary of each colour class has two-dimensional Lebesgue measure zero;
an empty class has empty boundary.

Source: [V. Kovač, *Coloring and density theorems for configurations of a given volume*
(§1, p. 2 in arXiv:2309.09973v3)][kovac2026coloring] (not read; unverified). -/
def IsJordanMeasurableColouring {n : ℕ} (χ : EuclideanSpace ℝ (Fin 2) → Fin n) : Prop :=
  ∀ i : Fin n, MeasureTheory.volume (frontier (χ ⁻¹' {i})) = 0

end MathlibExt.Geometry

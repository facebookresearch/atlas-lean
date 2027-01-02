/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Ordinal
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Cloud

/-!
# Polynomial bounds for the counters

The sizes used in the geometric construction involve only fixed powers, sums,
products and a division by two. Unary evaluation is sufficient even for the scale
used to clear the coordinate denominators.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X : Type} {c : X → Word} {n k : X → ℕ}

namespace Counts

variable (h : Counts c n)

include h

/-- The number of pair positions is a unary counter by `Karp.length_pairs`. -/
theorem pairs : Counts c (fun x => pairsCount (n x)) :=
  ((h.mul (h.sub (num c 1))).div (num c 2)).congr fun _ =>
    (Cslib.Complexity.Karp.length_pairs _).symm

/-- The upper bound for core size is a unary counter. -/
theorem core : Counts c (fun x => coreBound (n x)) :=
  (((num c 2).mul h).add ((num c 4).mul h.pairs)).add (num c 1)

/-- The number of intervals in one row is a unary counter. -/
theorem span : Counts c (fun x => Hardness.span (n x)) := (num c 100).mul (h.core.pow 4)

/-- The number of barriers at one hub is a unary counter. -/
theorem depth : Counts c (fun x => Hardness.depth (n x)) := ((num c 10).mul h.core).mul h.span

/-- The total number of vertices is a unary counter. -/
theorem size : Counts c (fun x => count (n x)) :=
  (h.mul (h.depth.add (num c 2))).add (h.pairs.mul ((num c 2).mul (h.span.add (num c 1))))

/-- The flip allowance is a unary counter given the target size as a count. -/
theorem allowance (hk : Counts c k) : Counts c (fun x => Hardness.allowance (n x) (k x)) :=
  (((num c 2).mul h.depth).mul hk).add (((num c 5).mul h.core).mul h.span)

/-- The coefficient range is a unary counter. -/
theorem radius : Counts c (fun x => Hardness.radius (n x)) :=
  (num c 6).mul ((((h.mul (h.depth.add (num c 2))).add h.pairs).add (num c 1)).pow 3)

/-- The interpolation scale is a unary counter. -/
theorem scale : Counts c (fun x => Hardness.scale (n x)) :=
  h.radius.mul ((h.pairs.add (num c 2)).pow 2)

/-- The spacing of the parabola hubs is a unary counter. -/
theorem stride : Counts c (fun x => Hardness.stride (n x)) :=
  (num c 10).mul ((h.depth.add (num c 2)).pow 2)

/-- The common bound for macro coordinates, counts and slopes is a unary counter. -/
theorem bound : Counts c (fun x => Hardness.bound (n x)) := by
  have e := h.stride.mul (h.add (num c 1))
  exact ((((num c 100).add h.size).add h.span).add h.core).add ((num c 2).mul e) |>.add
    (((num c 3).mul h.scale).mul ((e.add (num c 1)).pow 2))

end Counts

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

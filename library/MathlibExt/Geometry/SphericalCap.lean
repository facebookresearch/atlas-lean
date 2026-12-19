/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical caps on the unit sphere of `ℝ³`

The unit sphere `S²` of `EuclideanSpace ℝ (Fin 3)`, its closed spherical caps, and the normalized
surface measure of a set of `S²`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988Wanted

open MeasureTheory

/-- The unit sphere `S²` of `ℝ³`. -/
abbrev UnitSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The (closed) spherical cap of `S²` with pole `v ∈ S²` and height parameter `t`: the points `x`
of the sphere with `⟪x, v⟫ ≥ t`. -/
def sphericalCap (v : UnitSphere) (t : ℝ) : Set UnitSphere :=
  {x | t ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))}

/-- The normalized surface measure of a set of `S²` (the whole sphere has measure `1`): Mathlib's
measure `volume.toSphere` on the unit sphere, divided by its total mass. -/
noncomputable def normalizedArea (s : Set UnitSphere) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere s /
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ).toReal

end MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988Wanted

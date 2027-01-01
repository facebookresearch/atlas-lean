/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.SurfaceOrientation
import Mathlib

/-!
# Tests for the sign conventions of surface orientations

Reversing the chosen normal reverses the quarter-turn and swaps the order of positive
bases. The coordinate test fixes the absolute sign rather than only comparing two choices.
-/

namespace MathlibExtTest.Geometry.SurfaceOrientation

open MathlibExt.Geometry (SurfaceOrientation)
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem (Space)
open WantedExt.Geometry.SurfaceTangentPlaneWanted (tangentVectors)
open scoped RealInnerProductSpace

variable {S : Set Space} (o : SurfaceOrientation S) (p : S)

private noncomputable def opposite (a : SurfaceOrientation S) : SurfaceOrientation S :=
  ⟨-a.val, fun x => by
    obtain ⟨chart, unit, normal⟩ := a.property x
    refine ⟨chart, ?_, fun v hv => ?_⟩
    · simpa using unit
    · simp [normal v hv]⟩

example (v : Space) : (opposite o).quarterTurn p v = -o.quarterTurn p v := by
  simp only [SurfaceOrientation.quarterTurn, opposite, ContinuousMap.neg_apply,
    WithLp.ofLp_neg, map_neg, LinearMap.neg_apply, WithLp.toLp_neg]

example (u v : Space) : (opposite o).IsPositiveBasis p u v ↔ o.IsPositiveBasis p v u := by
  simp only [SurfaceOrientation.IsPositiveBasis, opposite, ContinuousMap.neg_apply,
    inner_neg_left, ← inner_neg_right, ← WithLp.toLp_neg, cross_anticomm]
  tauto

example (v : Space) : ¬o.IsPositiveBasis p v v := by
  simp [SurfaceOrientation.IsPositiveBasis]

example (hn : o.val p = !₂[0, 0, 1]) (hu : !₂[1, 0, 0] ∈ tangentVectors S p.val)
    (hv : !₂[0, 1, 0] ∈ tangentVectors S p.val) :
    o.quarterTurn p !₂[1, 0, 0] = !₂[0, 1, 0] ∧ o.IsPositiveBasis p !₂[1, 0, 0] !₂[0, 1, 0] := by
  refine ⟨?_, hu, hv, ?_⟩
  · simp [SurfaceOrientation.quarterTurn, hn, cross_apply]
  · norm_num [hn, cross_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vec3_dotProduct]

end MathlibExtTest.Geometry.SurfaceOrientation

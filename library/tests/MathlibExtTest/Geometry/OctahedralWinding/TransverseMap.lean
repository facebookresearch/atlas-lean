/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.TransverseMap
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

example (A : Coord 3 →L[ℝ] Coord 3) :
    transverse A 0 = 0 := by
  ext i
  simp [transverse, Matrix.vecMul, dotProduct]

example (u : Coord 3 →L[ℝ] ℝ) (v : Coord 3) (hu : u v = 1) :
    let A := ContinuousLinearMap.id ℝ (Coord 3) - u.smulRight v
    Function.Bijective (A + u.smulRight (transverse A u)) := by
  intro A
  refine transverse_bijective A u v (by simp [A, hu]) hu ?_
  intro w hw
  simpa [A, sub_eq_zero] using hw

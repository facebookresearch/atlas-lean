/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.CenteredSimplexVolume
import Mathlib.Tactic.NormNum.NatFactorial

/-! # Tests for the volume of the centered simplex -/

open MeasureTheory Set MathlibExt.Geometry.CenteredSimplex

namespace MathlibExtTest.CenteredSimplexVolume

-- In dimension one the centered simplex is the interval `[-1, 1]`, of length `2`.
example : volume.real (centeredSimplex 1) = 2 := by
  norm_num [volume_real_centeredSimplex one_pos]

example : volume.real (centeredSimplex 1) = volume.real (Icc (-1 : Fin 1 → ℝ) 1) := by
  congr 1
  ext y
  simp [mem_centeredSimplex_iff, Pi.le_def]

-- The value `2` agrees with Mathlib's volume of that interval.
example : volume.real (Icc (-1 : Fin 1 → ℝ) 1) = 2 := by
  norm_num [measureReal_def, Real.volume_Icc_pi]

-- In dimension two the triangle with vertices `(-1, -1)`, `(2, -1)`, `(-1, 2)` has area `9 / 2`.
example : volume.real (centeredSimplex 2) = 9 / 2 := by
  norm_num [volume_real_centeredSimplex two_pos]

-- In dimension three there is one factor `3! = 6` in the denominator.
example : volume.real (centeredSimplex 3) = 32 / 3 := by
  norm_num [volume_real_centeredSimplex three_pos, Nat.factorial]

end MathlibExtTest.CenteredSimplexVolume

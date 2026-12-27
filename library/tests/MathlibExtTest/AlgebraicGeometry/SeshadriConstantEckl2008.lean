/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.SeshadriConstantEckl2008
import Mathlib.Tactic.NormNum

/-!
# Tests for the ten-point Seshadri lower bound
-/

open MathlibExt.AlgebraicGeometry.SeshadriConstant
open MathlibExt.AlgebraicGeometry.SeshadriConstantWanted

example : (4 : ℝ) ≤ 13 * seshadriConstant10 := by
  simpa only [mul_comm] using
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 13)).mp eckl2008LowerBound_wanted

example : (3 / 10 : ℝ) < seshadriConstant10 :=
  lt_of_lt_of_le (by norm_num : (3 / 10 : ℝ) < 4 / 13) eckl2008LowerBound_wanted

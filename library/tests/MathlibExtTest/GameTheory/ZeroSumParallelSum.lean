/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ZeroSumParallelSum
import Mathlib.Tactic.NormNum

open Convexity Matrix MathlibExt.GameTheory.ZeroSumLP

-- Two one-action games with constant payoffs two and six produce diagonal payoffs and value 3/2.
private def oneByOne (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => x

private theorem value_oneByOne (x : ℝ) : matrixGameValue (oneByOne x) = x := by
  apply (matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 0) ?_ ?_).1
  all_goals intro i; simp [Matrix.vecMul_apply_eq_sum, Matrix.mulVec_apply_eq_sum, oneByOne,
    StdSimplex.weights_single]

example : matrixGameValue (parallelSum (oneByOne 2) (oneByOne 6)) = 3 / 2 := by
  rw [matrixGameValue_parallelSum] <;> norm_num [value_oneByOne]

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.IndependentLeftKernelRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests of pivot equations, with a non-identity pivot -/

open Matrix

-- A one-dimensional column space with two dependent rows; using A instead of A⁻¹ would fail.
example : let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of ![![2]]
    let D : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of ![![6], ![-8]]
    (D * A⁻¹).col 0 = ![3, -4] := by
  dsimp only
  funext i
  fin_cases i <;> norm_num [Matrix.mul_apply, Matrix.inv_subsingleton, Fin.sum_univ_one]

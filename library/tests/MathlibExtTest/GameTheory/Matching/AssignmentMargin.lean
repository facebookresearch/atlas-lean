/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.AssignmentMargin
import Mathlib.Tactic

open MathlibExt.GameTheory.AssignmentMargin MathlibExt.Combinatorics.SquareAssignment

private def diag (i j : Fin 2) : ℝ := if i=j then 2 else 0
example : permValue (Matrix.of diag) (Equiv.refl _) = 4 := by
  norm_num [permValue, diag, Fin.sum_univ_two]
example : permValue (Matrix.of diag) (Equiv.swap 0 1) = 0 := by
  norm_num [permValue, diag, Fin.sum_univ_two]
-- Radius one really can make both assignments optimal: all four perturbed entries equal one.
example : ∀ i j : Fin 2, |1 - diag i j| ≤ 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [diag]

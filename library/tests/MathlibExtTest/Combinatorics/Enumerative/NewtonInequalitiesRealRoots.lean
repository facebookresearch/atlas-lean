/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NewtonInequalitiesRealRoots
import Mathlib.Tactic.ComputeDegree

open Polynomial MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.NewtonInequalitiesRealRoots

-- `(X - 1) (X - 2) = X² - 3 X + 2` has only real zeros; at `n = 2` and `j = 1` the inequality reads
-- `(2 / 1) * (2 / 1) * (2 * 1) ≤ (-3) ^ 2`, that is `8 ≤ 9`.
example : ((1 + 1 : ℝ) / 1) * ((((2 : ℕ) : ℝ) - 1 + 1) / (((2 : ℕ) : ℝ) - 1)) *
    (((X - C 1) * (X - C 2) : ℝ[X]).coeff (1 - 1) *
      ((X - C 1) * (X - C 2) : ℝ[X]).coeff (1 + 1)) ≤
      ((X - C 1) * (X - C 2) : ℝ[X]).coeff 1 ^ 2 := by
  have h := newton_inequality_of_real_roots (p := (X - C 1) * (X - C 2)) (n := 2) (j := 1)
    le_rfl (by compute_degree!) ((Splits.X_sub_C 1).mul (Splits.X_sub_C 2)) le_rfl le_rfl
  exact_mod_cast h

end MathlibExtTest.Combinatorics.Enumerative.NewtonInequalitiesRealRoots

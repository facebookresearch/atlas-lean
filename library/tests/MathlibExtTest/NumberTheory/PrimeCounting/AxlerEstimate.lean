/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.PrimeCounting.AxlerEstimate

open AxlerEstimate Real

-- The formula at the start of its stated range, with both exponentials in the denominators.
example : aux 2.5 = exp 2.5 - 0.87 * (exp 2.5 + 2.5 + log (1 + 1.5 / exp 2.5 + 0.5 / exp 5)) := by
  norm_num [aux, exp_neg, div_eq_mul_inv, neg_mul]

-- The nonnegativity threshold is included, with no rounding.
example : 0 ≤ aux (1523 / 500) := AxlerEstimate.nonnegative _ (by norm_num)

-- Substitute the double logarithm used in the prime estimate.
example (n : ℝ) (hn : exp (exp 3.046) ≤ n) : 0 ≤ aux (log (log n)) := by
  have h := (le_log_iff_exp_le ((exp_pos _).trans_le hn)).mpr hn
  exact AxlerEstimate.nonnegative _ ((le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h)

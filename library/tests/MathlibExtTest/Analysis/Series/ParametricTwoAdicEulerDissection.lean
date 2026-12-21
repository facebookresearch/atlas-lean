/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.ParametricTwoAdicEulerDissection
import Mathlib.Tactic.NormNum

-- Keep only Euler factors of degree at most four. The first two outer factors at `p = -1`
-- retain the nontrivial degree-four residual, which is included on the Euler side below.
private def eulerPrefix (q : ℚ) (scale : ℕ) : ℚ :=
  ∏ k ∈ Finset.range (4 / scale), (1 - q ^ (scale * (k + 1)))

private def oddPrefix (q : ℚ) (scale : ℕ) : ℚ :=
  ∏ k ∈ Finset.range ((4 / scale + 1) / 2), (1 - q ^ (scale * (2 * k + 1)))

example :
    oddPrefix (1 / 2) 1 / eulerPrefix (1 / 2) 2 ^ (-2 : ℤ) = 14175 / 65536 ∧
      (oddPrefix (1 / 2) 2 / eulerPrefix (1 / 2) 4 ^ (-2 : ℤ)) ^ (-1 : ℤ) = 1024 / 675 ∧
      eulerPrefix (1 / 2) 1 / eulerPrefix (1 / 2) 4 = 21 / 64 := by
  norm_num [eulerPrefix, oddPrefix, Finset.prod_range_succ]

-- Exercise the public identity at a nonzero base and a negative real parameter.
example :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ 2 ^ j * ((1 / 2 : ℝ) ^ 2 ^ (j + 1)) ^ k)) /
        (∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ 2 ^ (j + 1) * ((1 / 2 : ℝ) ^ 2 ^ (j + 1)) ^ k)) ^
          (-2 : ℝ)) ^ ((-1 : ℝ) ^ j)
      = ∏' k : ℕ, (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
  have h : (-1 : ℝ) - 1 = -2 := by norm_num
  simpa only [h] using
    MetaMathlibExt.tprod_qPochhammer_twoAdic_parametric (q := 1 / 2) (p := -1)
      (hq₀ := by norm_num) (hq₁ := by norm_num)

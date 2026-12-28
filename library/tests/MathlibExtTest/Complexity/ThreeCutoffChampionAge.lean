/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeCutoffChampionAge
import Mathlib.Tactic

-- Propagate mass below an actual cutoff, accounting separately for upward and
-- downward replacements. These are two different full-support three-grade laws.
private def below (a b x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => let old := below a b x n
           old*(x+(1-x)*(1-a))+(1-old)*x*b
private def dropAt (a b x : ℚ) (n : ℕ) := below a b x n-below a b x (n+1)
private def equalDrifts (n : ℕ) := dropAt (3/5) (1/5) (2/3) n=dropAt (5/14) (5/24) (4/25) (n+1) ∧
  dropAt (3/5) (1/5) (7/8) n=dropAt (5/14) (5/24) (18/25) (n+1)

example : equalDrifts 0 ∧ equalDrifts 2 ∧
    below (3/5) (1/5) (2/3) 0 ≠ below (5/14) (5/24) (4/25) 1 := by
  norm_num [equalDrifts,dropAt,below]

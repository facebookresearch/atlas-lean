/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.JohnsonRadiusComparisons

open MathlibExt.Combinatorics.Coding.JohnsonBound Real

-- At the upper binary endpoint both improvements over half distance are visible.
example : johnsonRadius 2 (1 / 2) = 1 / 2 ∧
    (1 / 4 : ℝ) < 1 - √(1 - 1 / 2) ∧ 1 - √(1 - 1 / 2) ≤ johnsonRadius 2 (1 / 2) := by
  have h := radius_comparisons (q := 2) (x := 1 / 2) (by decide) (by norm_num) (by norm_num)
  exact ⟨by norm_num [johnsonRadius], by convert h.2.2 (by norm_num) using 1; norm_num, h.1⟩

-- At zero even the alphabet-independent improvement is not strict.
example : johnsonRadius 5 0 = 0 ∧ (1 : ℝ) - √(1 - 0) = 0 := by norm_num [johnsonRadius]

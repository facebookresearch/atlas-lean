/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.LogisticMapOneStepError
import Mathlib.Tactic.NormNum

open MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted
open MathlibExt.Dynamics.LogisticMapOneStepErrorWanted

-- Exact boundary `r = 2`: `p = 1 / 2`, signed error factor at `x = 0` is `1`.
example :
    (logisticMap 2 0 - (1 - 1 / (2 : ℝ))) / (0 - (1 - 1 / (2 : ℝ))) = 1 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |1 - 2 * x| < 1 := by
  have h := one_step_error 2 (by norm_num) (by norm_num)
  refine ⟨?_, h.2.1 (by norm_num)⟩
  have h0 := h.1 0 ⟨by norm_num, by norm_num⟩ (by norm_num)
  simpa using h0

-- `r = 3` boundary: `|1 - 3x| < 1` on `(0, 2/3)`, fails at `x = 2/3` and `x = 4/5`.
example :
    |1 - (3 : ℝ) * (1 / 2)| < 1 ∧
    ¬ |1 - (3 : ℝ) * (2 / 3)| < 1 ∧
    ¬ |1 - (3 : ℝ) * (4 / 5)| < 1 := by
  have h := (one_step_error 3 (by norm_num) (by norm_num)).2.2 (by norm_num)
  refine ⟨(h (1 / 2) ⟨by norm_num, by norm_num⟩).mpr (by norm_num), ?_, ?_⟩
  · rw [h (2 / 3) ⟨by norm_num, by norm_num⟩]; norm_num
  · rw [h (4 / 5) ⟨by norm_num, by norm_num⟩]; norm_num

-- Interior `r = 3 / 2`: exact quotient check at `x = 1` (`p = 1 / 3`).
example :
    (logisticMap (3 / 2) 1 - (1 - 1 / (3 / 2 : ℝ))) / (1 - (1 - 1 / (3 / 2 : ℝ))) = -1 / 2 := by
  have h := (one_step_error (3 / 2) (by norm_num) (by norm_num)).1 1
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  rw [h]; norm_num

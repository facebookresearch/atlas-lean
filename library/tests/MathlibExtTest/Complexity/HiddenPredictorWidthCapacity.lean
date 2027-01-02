/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenPredictorWidthCapacity
import Mathlib.Tactic

-- For h ≥ 1 and d > 0, sum the stationary ticket weights at taken:untaken odds d:1.
-- Each step up multiplies the weight by d; incorrect directions switch at half-width.
private def err (d h : ℕ) := let s := List.range (2*h)
  let wrong := (s.map fun j => d^j*(if j<h then d else 1)).sum
  let mass := (s.map fun j => d^j*(d+1)).sum
  (wrong:ℚ)/mass

-- At doubled hardware width the 2:1 branch is mimicked by a 4:1 branch
-- on 5/9 of traces plus a fair branch on the rest, at two distinct requested widths.
example : err 2 2=(5/9)*err 4 1+(4/9)*(1/2) ∧ err 2 6=(5/9)*err 4 3+(4/9)*(1/2) := by
  norm_num [err,List.range_succ,List.sum_append]

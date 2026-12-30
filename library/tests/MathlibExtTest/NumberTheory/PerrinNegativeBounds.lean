/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PerrinNegativeBounds
import MathlibExt.NumberTheory.PerrinNegSquares

namespace MetaMathlibExt

open PerrinNegSq

-- At the first allowed index the backward recurrence gives R(-6) = -2.
example : ra ^ ((6 : ℝ) / 2 - 3 * 10 ^ 15 * Real.log 6) < 2 ∧
    2 < 2.01 * ra ^ ((6 : ℝ) / 2) := by
  have h := perrinNeg_abs_bounds ra_cube (k := 6) (by decide)
  norm_num [perrinNeg] at h ⊢
  exact h

-- The lower inequality remains strict when the absolute value is one.
example {α : ℝ} (hα : α ^ 3 = α + 1) :
    α ^ ((7 : ℝ) / 2 - 3 * 10 ^ 15 * Real.log 7) < 1 := by
  have h := (perrinNeg_abs_bounds hα (k := 7) (by decide)).1
  norm_num [perrinNeg] at h ⊢
  exact h

-- The first index covered by the uniform upper estimate has R(-34) = 86.
example : 86 < 2.01 * ra ^ ((34 : ℝ) / 2) := by
  have h := (perrinNeg_abs_bounds ra_cube (k := 34) (by decide)).2
  norm_num [perrinNeg] at h ⊢
  exact h

end MetaMathlibExt

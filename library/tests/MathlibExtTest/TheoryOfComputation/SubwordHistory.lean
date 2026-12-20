/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.SubwordHistory

/-!
# Tests for `extended_subwordHistory_eval`
-/

namespace Cslib.SubwordHistoryWanted.Test

/-- The history `ab` over `ℕ`, with letters `a = 0` and `b = 1`. -/
def ab : SubwordHistory ℕ := .monomial [0, 1]

/-- `|aab|_{ab} = 2`. -/
example : eval ab [0, 0, 1] = 2 := by decide

/-- A positive scalar multiple: `3(ab)` has value `3 · 2 = 6` in `aab`. -/
example : eval (scalarMul 3 ab) [0, 0, 1] = 6 := by
  rw [(extended_subwordHistory_eval ab 3 0 [0, 0, 1]).1]
  decide

/-- A negative scalar multiple: `-2(ab)` has value `-4` in `aab`. -/
example : eval (scalarMul (-2) ab) [0, 0, 1] = -4 := by
  rw [(extended_subwordHistory_eval ab (-2) 0 [0, 0, 1]).1]
  decide

/-- The zero scalar multiple vanishes in every word. -/
example (SH : SubwordHistory ℕ) (w : List ℕ) : eval (scalarMul 0 SH) w = 0 := by
  rw [(extended_subwordHistory_eval SH 0 0 w).1, Int.zero_mul]

/-- A power: `∏^3 (ab)` has value `2 ^ 3 = 8` in `aab`. -/
example : eval (powSH ab 3) [0, 0, 1] = 8 := by
  rw [(extended_subwordHistory_eval ab 0 3 [0, 0, 1]).2]
  decide

/-- The zeroth power is `λ`, with value `1`. -/
example (SH : SubwordHistory ℕ) (w : List ℕ) : eval (powSH SH 0) w = 1 := by
  rw [(extended_subwordHistory_eval SH 0 0 w).2, Int.pow_zero]

/-- Both parts together: a scalar multiple of a power. -/
example (SH : SubwordHistory ℕ) (c : ℤ) (e : ℕ) (w : List ℕ) :
    eval (scalarMul c (powSH SH e)) w = c * eval SH w ^ e := by
  rw [(extended_subwordHistory_eval _ c 0 w).1, (extended_subwordHistory_eval SH 0 e w).2]

end Cslib.SubwordHistoryWanted.Test

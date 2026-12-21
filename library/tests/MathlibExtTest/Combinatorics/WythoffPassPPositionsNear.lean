/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffPassGrundyOne
import MathlibExt.Combinatorics.WythoffPassPPositionsCorner
import MathlibExt.Combinatorics.WythoffPassPPositionsNear

namespace MetaMathlibExt.WythoffPassPPositionsNearTest

-- In the corner, where the equivalence with Grundy value `1` does not apply: `(6, 7)` lies in
-- the set `B`, so it is a P-position with the pass available, and the theorem applies to it.
example : ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
    (((6 : ℕ) : ℤ) - v) ^ 2 + (((7 : ℕ) : ℤ) - w) ^ 2 ≤ 20 := by
  refine wythoffPass_pPosition_near_wythoff_pPosition 6 7 ?_
  refine (wythoffPass_pPositions_le_eight 6 7 (by decide) (by decide)).2.1.mpr ?_
  rw [mem_wythoffPassSetB_iff]
  decide

-- Away from the corner, a position of classical Grundy value `1` is a P-position with the pass
-- available, so the theorem applies to it.
example (x y : ℕ) (hxy : 9 ≤ x ∨ 9 ≤ y) (h : wythoffPassGrundy x y false = 1) :
    ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
      ((x : ℤ) - v) ^ 2 + ((y : ℤ) - w) ^ 2 ≤ 20 :=
  wythoffPass_pPosition_near_wythoff_pPosition x y
    ((wythoffPassGrundy_true_eq_zero_iff x y hxy).mpr h)

end MetaMathlibExt.WythoffPassPPositionsNearTest

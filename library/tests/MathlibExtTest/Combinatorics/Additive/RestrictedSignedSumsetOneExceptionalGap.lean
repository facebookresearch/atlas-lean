/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetOneExceptionalGap
import Mathlib.Data.Fin.VecNotation

/-! # Tests for restricted signed fourfold sumsets with exactly one exceptional gap

For `A = {1, 3, 5, 7, 11}` the gaps are `2, 2, 2, 4` and `2 * 1 = 2`, so exactly the last gap is
exceptional and the restricted signed fourfold sumset has at least `26` elements.
-/

namespace MathlibExtTest.Combinatorics.Additive.RestrictedSignedSumsetOneExceptionalGap

open MetaMathlibExt

/-- For `a = (1, 3, 5, 7, 11)` only the gap `11 - 7 = 4` differs from `2 * 1`. -/
example : ((restrictedSignedSumset 4 (orderedFinset ![(1 : ℤ), 3, 5, 7, 11])).card : ℤ) ≥ 26 :=
  card_restrictedSignedSumset_four_ge_of_one_exceptional_gap _
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide)

end MathlibExtTest.Combinatorics.Additive.RestrictedSignedSumsetOneExceptionalGap

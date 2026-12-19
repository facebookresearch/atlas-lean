/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetLowerBounds

open MetaMathlibExt

-- With `h = k` and no zero, the first bound is attained by `{1, 2, 3}`.
example : (restrictedSignedSumset 3 {1, 2, 3}).card = 7 := by
  apply le_antisymm (by decide +kernel)
  have h := (card_restrictedSignedSumset_general_lower_bounds 3 3 {1, 2, 3}
    (by decide) le_rfl (by decide) (by decide)).1 (by decide)
  omega

-- With `h = k` and zero in the set, the second bound is attained by `{0, 1, 2}`.
example : (restrictedSignedSumset 3 {0, 1, 2}).card = 4 := by
  apply le_antisymm (by decide +kernel)
  have h := (card_restrictedSignedSumset_general_lower_bounds 3 3 {0, 1, 2}
    (by decide) le_rfl (by decide) (by decide)).2 (by decide)
  omega

-- With `h = 1` the first bound is attained by `{1, 2, 3, 4}`.
example : (restrictedSignedSumset 1 {1, 2, 3, 4}).card = 8 := by
  apply le_antisymm (by decide +kernel)
  have h := (card_restrictedSignedSumset_general_lower_bounds 1 4 {1, 2, 3, 4}
    (by decide) (by decide) (by decide) (by decide)).1 (by decide)
  omega

-- With zero in the set and two adjoined elements, the second bound is attained by
-- `{0, 1, 2, 3}` for `h = 2`.
example : (restrictedSignedSumset 2 {0, 1, 2, 3}).card = 10 := by
  apply le_antisymm (by decide +kernel)
  have h := (card_restrictedSignedSumset_general_lower_bounds 2 4 {0, 1, 2, 3}
    (by decide) (by decide) (by decide) (by decide)).2 (by decide)
  omega

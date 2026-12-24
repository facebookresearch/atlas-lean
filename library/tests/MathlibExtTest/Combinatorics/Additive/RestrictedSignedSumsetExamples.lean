/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetExamples

/-! # Tests for small restricted signed sumsets

The set `{0, 1, 2, 4, 6}` has `21 = 8 * 5 - 19` restricted signed fourfold sums without being a
dilate of `{0, 1, 2, 3, 4}`, and the odd progression `{1, 3, 5, 7, 9}` has `25`.
-/

namespace MathlibExtTest.Combinatorics.Additive.RestrictedSignedSumsetExamples

open MetaMathlibExt

/-- `{0, 1, 2, 4, 6}` attains `8 * 5 - 19` restricted signed fourfold sums but is no dilate of
`{0, 1, 2, 3, 4}`. -/
example : (restrictedSignedSumset 4 {0, 1, 2, 4, 6}).card = 8 * 5 - 19 ∧
    ∀ d : ℤ, ({0, 1, 2, 4, 6} : Finset ℤ) ≠ scaleFinset d (zeroInterval 5) :=
  ⟨card_restrictedSignedSumset_four_counterexample, ne_scaleFinset_zeroInterval_five⟩

/-- The odd progression `{1, 3, 5, 7, 9}` has `25` restricted signed fourfold sums. -/
example : (restrictedSignedSumset 4 {1, 3, 5, 7, 9}).card = 25 :=
  card_restrictedSignedSumset_four_odd_five

end MathlibExtTest.Combinatorics.Additive.RestrictedSignedSumsetExamples

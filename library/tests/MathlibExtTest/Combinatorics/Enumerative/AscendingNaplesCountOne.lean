/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscendingNaplesCountOne

open scoped BigOperators
open MetaMathlibExt

example (n : ℕ) :
    (ascendingNaplesCount n 1 : ℚ) =
      ∑ i ∈ Finset.range (n + 1), (catalan i : ℚ) * fineNumber (n - i) :=
  ascendingNaplesCount_one_eq_sum n

example : ascendingNaplesCount 3 1 = 8 := by decide +kernel

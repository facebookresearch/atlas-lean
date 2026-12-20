/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwordUpPowDown

/-! # Regression tests for the up-run-and-down recurrence -/

namespace MetaMathlibExt

open DyckStep

example : nondecreasingDyckSubwordTotal [U, U, D] 1 = 0 := by decide +kernel
example : nondecreasingDyckSubwordTotal [U, U, D] 2 = 1 := by decide +kernel
example : nondecreasingDyckSubwordTotal [U, U, D] 3 = 4 := by decide +kernel
example : nondecreasingDyckSubwordTotal [U, U, D] 4 = 14 := by decide +kernel

example : (nondecreasingDyckSubwordTotal [U, U, D] 4 : ℤ) =
    3 * (nondecreasingDyckSubwordTotal [U, U, D] 3 : ℤ) -
      (nondecreasingDyckSubwordTotal [U, U, D] 2 : ℤ) + 3 := by
  have h := (nondecreasingDyck_subword_U_pow_D 2 (by decide)).1 4 (by decide)
  change (nondecreasingDyckSubwordTotal [U, U, D] 4 : ℤ) =
    3 * (nondecreasingDyckSubwordTotal [U, U, D] 3 : ℤ) -
      (nondecreasingDyckSubwordTotal [U, U, D] 2 : ℤ) + 1 + 2 * 1 at h
  omega

end MetaMathlibExt

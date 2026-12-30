/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseenUpperBound
import MathlibExt.Probability.BerryEsseenUpperBound.Certificate

/-!
# Tests for the upper bound of the Berry–Esseen constant and its checker
-/

open MathlibExt.Probability.BerryEsseenUpperBound

example : BerryEsseenConstant.value ≤ 5129 / 10000 :=
  BerryEsseenWanted.korolevShevtsova2009UpperBound_holds

-- Quotients are rounded up, as Mathlib's `⌈/⌉` does, and the quotient by zero is zero.
example (a b : ℕ) : mulUp a b = a * b ⌈/⌉ scale := rfl

example (a b : ℕ) : divUp a b = a * scale ⌈/⌉ b := rfl

example : divUp 2 3 = 66666666666667 := by decide +kernel

example : divUp 7 0 = 0 := by decide +kernel

-- The square root of `4` is bounded by `2.00000000000001`, and `exp (-0)` by `1`.
example : sqrtUp 400000000000000 = 200000000000001 := by decide +kernel

example : expNegUp 0 = scale := by decide +kernel

-- A box that passes with a coarse grid, and a longer one that does not.
example : checkBox 50000000000000 66825511534566 0 100000000000000 3 0 = true := by
  decide +kernel

example : checkBox 50000000000000 100000000000000 0 100000000000000 3 0 = false := by
  decide +kernel

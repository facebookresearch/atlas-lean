/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamanujanFiveThresholds

-- The integer immediately before the fifth threshold has only four primes in its interval.
example : Nat.primeCounting 40 - Nat.primeCounting 20 = 4 := by decide +kernel

-- Real, nonintegral endpoints are covered too.
example (x : ℝ) (hx : 29 ≤ x) : 4 ≤ Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ :=
  (Nat.primeCounting_dyadic_first_five x).2.2.2.1 hx

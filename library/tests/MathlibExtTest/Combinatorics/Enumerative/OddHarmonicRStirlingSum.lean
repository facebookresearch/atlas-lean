/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OddHarmonicRStirlingSum

open Finset MetaMathlibExt

-- With n = 3 and r = 4 the last odd harmonic difference is negative.
example : (∑ k ∈ Icc (1 : ℕ) 3, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ 4 *
    (k.centralBinom : ℚ) * (1 - oddHarmonic (k - 1))) = -19 / 16 := by decide +kernel

example : (((3 : ℕ).centralBinom : ℚ) / 4 ^ 3) * ∑ k ∈ range 4,
    (-1 : ℚ) ^ k * k.factorial * (rStirlingSecond (4 + (3 - k)) 3 (3 - k) : ℚ) *
      (Nat.choose 3 k : ℚ) * 4 ^ k / k.centralBinom * (oddHarmonic 3 - oddHarmonic k) =
    -19 / 16 := by decide +kernel

-- The degree-zero specialization has value 1/2 at n = 2.
example : ((2 : ℕ).centralBinom : ℚ) / 4 ^ 2 * oddHarmonic 2 = 1 / 2 := by decide +kernel

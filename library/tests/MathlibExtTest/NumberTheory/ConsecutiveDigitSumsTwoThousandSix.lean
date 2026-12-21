/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveDigitSumsTwoThousandSix

open MetaMathlibExt

example (n : ℕ) (h : 2006 ∣ (Nat.digits 10 n).sum) (h' : 2006 ∣ (Nat.digits 10 (n + 1)).sum) :
    223 ≤ ((Nat.digits 10 n).takeWhile (· == 9)).length :=
  consecutive_digit_sums_2006_trailing_nines.2.1 n h h'

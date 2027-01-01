/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CentralBinomOddHarmonicRecurrence
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

example : centralBinomPowSum oddHarmonic 0 2 = 1 := by
  rw [(centralBinomPowSum_oddHarmonic_recursion 2).1]
  norm_num [oddHarmonic_succ, Nat.centralBinom, Nat.choose]

-- The lower moments contribute nothing at r = 1, and exactly twice the first moment at r = 2.
example (n : ℕ) : 3 * centralBinomPowSum oddHarmonic 1 n =
    n * ((n.centralBinom : ℚ) / 4 ^ n) * ((2 * n + 1) * oddHarmonic n + 1) -
      centralBinomPowSum 1 1 n := by
  have h := (centralBinomPowSum_oddHarmonic_recursion n).2 1 le_rfl
  norm_num [Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)] at h
  exact h

example (n : ℕ) : 5 * centralBinomPowSum oddHarmonic 2 n =
    (n : ℚ) ^ 2 * ((n.centralBinom : ℚ) / 4 ^ n) * ((2 * n + 1) * oddHarmonic n + 1) -
      centralBinomPowSum 1 2 n + 2 * centralBinomPowSum oddHarmonic 1 n := by
  have h := (centralBinomPowSum_oddHarmonic_recursion n).2 2 (by decide)
  norm_num [Icc_self] at h
  exact h

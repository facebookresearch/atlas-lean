/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DistinctMultiplesIntervalDiag
import Mathlib.Tactic.NormNum

/-!
# Testing the diagonal bounds against the interval predicate
-/

open Filter MetaMathlibExt Real

-- Any admissible length obeys the lower bound, not just the least admissible length.
example : ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, HasDistinctMultiplesInInterval n n L →
    (2 / sqrt (exp 1) - 1) * n * sqrt (log n / log (log n)) < L := by
  filter_upwards [distinctMultiplesIntervalLength_diag_bounds 1 zero_lt_one] with n hn L hL
  exact hn.1.trans_le (by exact_mod_cast distinctMultiplesIntervalLength_le_iff.mpr hL)

-- Rounding the upper estimate up gives an actual interval with representatives.
example : ∀ᶠ n : ℕ in atTop, HasDistinctMultiplesInInterval n n ⌈3 * n * sqrt (log n)⌉₊ := by
  filter_upwards [distinctMultiplesIntervalLength_diag_bounds 1 zero_lt_one] with n hn
  apply distinctMultiplesIntervalLength_le_iff.mp
  have h : (distinctMultiplesIntervalLength n n : ℝ) < 3 * n * sqrt (log n) := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hn.2
  exact_mod_cast h.le.trans (Nat.le_ceil _)

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Streaming.MisraGriesFrequentItems

/-! # The filtered second pass for strict heavy hitters -/

open Cslib.Algorithms.Lean.MisraGries

-- A late light item can survive the first pass but must not be in the final output.
example : candidates 3 ([0, 0, 0, 1] : List ℕ) = {0, 1} ∧
    frequentItems 3 ([0, 0, 0, 1] : List ℕ) = {0} := by decide

-- Equality is not enough: the exact threshold here is one, and no item passes it.
example : frequentItems 2 ([0, 1] : List ℕ) = ∅ := by decide

-- In this stream cancellation erased one occurrence of the heavy item. The pass counts
-- its actual occurrences, not the residual counter and not all the discarded items.
example : counter (run 3 ([0, 1, 2, 0, 0] : List ℕ)).1 0 = 2 ∧
    recount ([0, 1, 2, 0, 0] : List ℕ) [(0, 0)] = [(0, 3)] ∧
    frequentItems 3 ([0, 1, 2, 0, 0] : List ℕ) = {0} := by decide

-- With k = 1 no key is strictly more frequent than the entire stream.
example : frequentItems 1 ([2, 2, 2] : List ℕ) = ∅ := by decide
example : frequentItems 5 ([] : List ℕ) = ∅ := by decide

-- At k = 0 the cross-product threshold never holds; quotient language requires k ≥ 1.
example : frequentItems 0 ([4] : List ℕ) = ∅ ∧ (1 : ℕ) / 0 < 1 := by decide

-- More than one frequent item can be returned.
example : frequentItems 3 ([0, 1, 0, 1, 2] : List ℕ) = {0, 1} := by decide

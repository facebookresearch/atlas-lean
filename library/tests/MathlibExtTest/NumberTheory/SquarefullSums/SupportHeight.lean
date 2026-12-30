/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.SupportHeight
import Mathlib.Tactic.Linarith

/-!
# A fixed height retains at least three quarters of the weight
-/

open MathlibExt.NumberTheory.SquarefullSums

open Finset

example (p T : ℕ) (hT : 1 < T) :
    3 * splitMass p T / 4 ≤
      ∑ U ∈ (splitPrimes p T).powerset with (∏ q ∈ U, q) ≤ T ^ 32, weight U := by
  have he := sum_filter_add_sum_filter_not (splitPrimes p T).powerset
    (fun U => T ^ 32 < ∏ q ∈ U, q) weight
  simp only [not_lt, sum_weight] at he
  linarith [large_supports_le p T hT]

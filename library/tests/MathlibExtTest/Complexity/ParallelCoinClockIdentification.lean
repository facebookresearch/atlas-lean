/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParallelCoinClockIdentification
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (r s : ℝ) (pr : 0<r) (ps : 0<s) (T : Finset ℝ)
    (size : 6≤T.card) :
    ∃ t∈T,(1-exp (-(t*r)))^2≠1-exp (-(t*s)) := by
  by_contra! eq
  have v := (parallel_coin_clock_identification [r,r] [s] (by simp [pr]) (by simp [ps]) T
    (by simpa using size)).mp (by intro t h; simpa [pow_two] using eq t h)
  have same := v.length_eq; simp at same

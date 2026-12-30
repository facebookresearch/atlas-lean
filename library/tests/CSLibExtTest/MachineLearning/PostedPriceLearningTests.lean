/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PostedPriceLearning
import Mathlib.Tactic

/-!
# Tests for learning a buyer's price

* $2^{64}$ rounds: binary search with $64$ halvings loses $63/2$ at the value $1/2$, while the
  squaring search with $7$ phases loses at most $12$ at every value in $[0, 1]$.
* No rounds: every seller has regret $0$.
* One phase ($K = 0$) and two rounds: the squaring search loses at most $3$ at every value in
  $[0, 1]$.
* The squaring search with one phase at the value $1/2$ over two rounds, computed from its
  definition: a sale at $1/2$, then a refusal at $1$, regret $1/2$.
* Binary search with one halving at the value $1/2$ has regret $0$ over every number of rounds
  from $1$ on.

The example with one phase and the bound $3$ assumes $0 \le v \le 1$, and the last example $T \ge
1$; every other hypothesis of the theorems used is proved.
-/

open Cslib.MachineLearning.PostedPrice

namespace CSLibExtTest.MachineLearning.PostedPriceLearning

-- `2^64` rounds: binary search loses `63/2` at the value `1/2`, the squaring search at most `12`.
example : regret (binarySearch 64) (1 / 2) (2 ^ 64) = 63 / 2 ∧
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → regret (squaringSearch 6) v (2 ^ 64) ≤ 12 := by
  refine ⟨?_, fun v hv0 hv1 => ?_⟩
  · rw [regret_binarySearch_half (by norm_num) (by norm_num)]
    norm_num
  · have h := regret_squaringSearch_le 6 (2 ^ 64) hv0 hv1 (by norm_num)
    have e : (3 * ((6 : ℕ) : ℝ) / 2 + 3) = 12 := by norm_num
    rw [e] at h
    exact h

-- No rounds: no regret.
example (A : Seller) (v : ℝ) : regret A v 0 = 0 := by simp [regret]

-- One phase (`K = 0`) and at most two rounds: the regret is at most `3`.
example (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : regret (squaringSearch 0) v 2 ≤ 3 := by
  have h := regret_squaringSearch_le 0 2 hv0 hv1 (by norm_num)
  norm_num at h
  linarith

-- The squaring search with `K = 0` at the value `1/2`: a sale at `1/2`, then a refusal at `1`.
example : regret (squaringSearch 0) (1 / 2) 2 = 1 / 2 := by
  norm_num [regret, price, answers, squaringSearch, ofAutomaton, squaringOffer, squaringNext,
    step, Finset.sum_range_succ]

-- Binary search with one halving at the value `1/2` has no regret.
example (T : ℕ) (hT : 1 ≤ T) : regret (binarySearch 1) (1 / 2) T = 0 := by
  rw [regret_binarySearch_half le_rfl hT]
  norm_num

end CSLibExtTest.MachineLearning.PostedPriceLearning

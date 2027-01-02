/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.CoinBetting

/-!
# Tests for coin betting with nonnegative initial wealth and outcomes in `[-1, 1]`

* The first bet is `0`, so the wealth after the first round is `ε`, for every sequence.
* With `g ≡ 1`, the second bet is `ε (exp(2/3) - 1) / (2 √3)`.
* With the comparator `0`, the learner never loses more than its initial wealth.
* With alternating signs `1, -1`, the wealth after two rounds is at least `ε / √3`.
-/

open Finset Real

namespace Cslib.MachineLearning.CoinBetting

/-! ### The first rounds -/

-- The first bet is `0`.
example (ε : ℝ) (g : ℕ → ℝ) : bet ε g 0 = 0 := by
  simp [bet, potential]

-- The wealth after the first round is `ε`.
example (ε : ℝ) (g : ℕ → ℝ) : wealth ε g 1 = ε := by
  simp [wealth, bet, potential]

-- With `g ≡ 1`, the second bet is `ε (exp(2/3) - 1) / (2 √3)`.
example (ε : ℝ) : bet ε (fun _ ↦ 1) 1 = ε * (exp (2 / 3) - 1) / (2 * √3) := by
  simp only [bet, potential, range_one, sum_singleton]
  norm_num
  ring_nf

/-! ### The comparator `0` -/

-- The learner never loses more than its initial wealth.
example {ε : ℝ} (hε : 0 < ε) {g : ℕ → ℝ} (T : ℕ) (hg : ∀ t < T, |g t| ≤ 1) :
    -ε ≤ ∑ t ∈ range T, g t * bet ε g t := by
  have h := (coinBetting_regret_le hε T hg 0).1
  simp only [zero_sub, mul_neg, sum_neg_distrib, abs_zero, zero_mul, add_zero] at h
  linarith

/-! ### Alternating signs -/

-- With the gains `1, -1`, the wealth after two rounds is at least `ε / √3`.
example {ε : ℝ} (hε : 0 ≤ ε) : ε / √3 ≤ wealth ε (fun t ↦ (-1) ^ t) 2 := by
  have h := (coinBetting_wealth_ge hε (g := fun t ↦ (-1) ^ t) 2
    (fun t _ ↦ by simp [abs_pow])).1
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one] at h
  norm_num [potential] at h
  simpa [div_eq_mul_inv] using h

end Cslib.MachineLearning.CoinBetting

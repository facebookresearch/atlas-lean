/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DoublingTrick

/-!
# Tests for the doubling trick

* The first $2^2 - 1 = 3$ rounds are epoch $0$ (round $0$) and epoch $1$ (rounds $1$ and $2$).
* With $c = 0$: if every initial segment of every epoch has a nonpositive sum, so does every
  initial segment of the rounds.
* A small horizon: the sequence equal to $1$ at round $0$ and $0$ elsewhere satisfies the
  hypothesis with $c = 1$, and the bound at $T = 1$ reads $1 \le 2 + \sqrt 2$.
-/

namespace CSLibExtTest.MachineLearning.DoublingTrick

open Finset Real Cslib.MachineLearning.DoublingTrick

example (r : ℕ → ℝ) :
    ∑ t ∈ range 3, r t = ∑ t ∈ Ico 0 1, r t + ∑ t ∈ Ico 1 3, r t := by
  simpa [sum_range_succ] using sum_range_two_pow_eq_sum_epochs r 2

-- `c = 0`.
example (r : ℕ → ℝ)
    (h : ∀ j k, k ≤ 2 ^ j → ∑ t ∈ Ico (2 ^ j - 1) (2 ^ j - 1 + k), r t ≤ 0)
    {T : ℕ} (hT : 1 ≤ T) : ∑ t ∈ range T, r t ≤ 0 := by
  have := sum_range_le_of_epoch_bounds r 0 (fun j k hk => by simpa using h j k hk) hT
  simpa using this

private def first : ℕ → ℝ := fun t => if t = 0 then 1 else 0

private theorem first_hyp (j k : ℕ) (_ : k ≤ 2 ^ j) :
    ∑ t ∈ Ico (2 ^ j - 1) (2 ^ j - 1 + k), first t ≤ 1 * √((2 : ℝ) ^ j) := by
  have hs : ∑ t ∈ Ico (2 ^ j - 1) (2 ^ j - 1 + k), first t ≤ 1 := by
    simp only [first, sum_ite_eq']
    split_ifs <;> norm_num
  have h1 : (1 : ℝ) ≤ √((2 : ℝ) ^ j) :=
    Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
  linarith

example : (1 : ℝ) ≤ 2 + √2 := by
  have h := sum_range_le_of_epoch_bounds first 1 first_hyp (le_refl 1)
  simpa [first] using h

end CSLibExtTest.MachineLearning.DoublingTrick

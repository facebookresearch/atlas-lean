/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MinimaxRepetitionVote
import Mathlib.Tactic

/-! # Fair ties and a finite sample-size obstruction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.2.3, Proposition 2.22, p. 23, concerns decision amplification. The exact risks and numerical lower bounds below test this symmetric model, not examples from the book. -/

namespace MinimaxRepetitionVoteTest
open ProbabilityTheory.MinimaxRepetitionVote Finset

-- At a one-quarter flip rate, two trials and a fair tie coin have the same risk as one.
-- Three trials improve it; a fourth trial with a fair tie coin leaves that risk unchanged.
example : risk 1 (1/4) = 1/4 ∧ risk 2 (1/4) = 1/4 ∧ risk 3 (1/4) = 5/32 ∧
    risk 4 (1/4) = 5/32 := by
  have h (n : ℕ) := binomial n (p := 1/4) (by norm_num) (by norm_num)
  rw [h 1, h 2, h 3, h 4]
  norm_num [sum_range_succ, Nat.choose]

-- With no observations, any private randomization is just a guess. Fair randomization
-- equalizes the errors; a deterministic false answer makes the true-label error one.
example : errors (n := 0) (1/4) majority = (1/2, 1/2) ∧
    errors (n := 0) (1/4) (fun _ ↦ 0) = (0, 1) := by
  have h : risk 0 (1/4) = 1/2 := by
    rw [binomial 0 (by norm_num) (by norm_num)]; norm_num
  constructor
  · simpa only [h] using (minimax 0 (p := 1/4) (by norm_num) (by norm_num)).1
  · norm_num [errors, mass, Finset.card_compl]

-- This rules out every randomized rule on at most seven reports, not just a particular
-- deterministic cutoff. With correctness 9/16 the one-third target requires at least eight.
example (n : ℕ) (D : Finset (Fin n) → ℝ) (hD : ∀ S, D S ∈ Set.Icc (0:ℝ) 1)
    (ok : max (errors (7/16) D).1 (errors (7/16) D).2 ≤ 1/3) : 8 ≤ n := by
  have H := necessary n (g := 1/16) (by norm_num) (by norm_num) D hD
    (by rw [show (1 / 2 - 1 / 16 : ℝ) = 7 / 16 by norm_num]; exact ok)
  by_contra! hn
  have low : (n : ℝ) ≤ 7 := by exact_mod_cast (show n ≤ 7 by omega)
  linarith

end MinimaxRepetitionVoteTest

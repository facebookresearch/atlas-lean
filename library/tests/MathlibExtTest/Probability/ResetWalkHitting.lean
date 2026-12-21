/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ResetWalkHitting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # A reset after visiting the top and an exact median tie

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35 and §2.5, Problem 2.10(1), p. 44; these explicit short walks and finite counts are tests of the construction here, not examples or solutions printed in the source.
-/

open ProbabilityTheory.ResetWalk

-- The word visits two, then ends at zero. The separated successes never visit two.
example : seen (0 : Fin 3) 2 [true, true, false] = true ∧
    walk (0 : Fin 3) [true, true, false] = 0 ∧ seen (0 : Fin 3) 2 [true, false, true] = false := by
  decide

private lemma counts (k : ℕ) (hk : k ≤ 4) :
    avoiding (0 : Fin 3) 2 k = ([1, 2, 3, 5, 8] : List ℕ)[k]! := by interval_cases k <;> decide

-- At time three only 3/8 have hit; at time four exactly half have hit. Equality qualifies.
example : pairMedian (0 : Fin 3) 2 = 4 := by
  rw [median_iff]; constructor
  · rw [tail, counts 4 (by decide)]; norm_num
  · intro k hk; interval_cases k <;> rw [tail, counts _ (by decide)] <;> norm_num

-- The mean differs from the median. Starting above a target must first await a reset.
example : HasSum (tail (0 : Fin 3) 2) 6 ∧ HasSum (tail (2 : Fin 3) 1) 4 := by
  constructor
  · convert mean_time (0 : Fin 3) 2 using 1; norm_num
  · convert mean_time (2 : Fin 3) 1 using 1; norm_num

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierParentBBinomial

open MetaMathlibExt

-- Below the offset the sum is empty; a truncated natural upper bound would count i = 0.
example : schreierParentB 2 2 2 = 0 := by
  rw [schreierParentB_eq_sum_choose (s := 2) (p := 2) (n := 2) (by decide) (by decide) (by decide)]
  decide

-- The first term enters at n = 3, and the first positive-index term enters at n = 8.
example : schreierParentB 2 2 3 = 1 ∧ schreierParentB 2 2 7 = 1 ∧ schreierParentB 2 2 8 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [schreierParentB_eq_sum_choose (by decide) (by decide) (by decide)] <;> decide

-- At a multiple of sp + 1 the recurrence still agrees with the sum.
example : schreierParentB 2 2 10 = 4 := by
  rw [schreierParentB_eq_sum_choose (s := 2) (p := 2) (n := 10) (by decide) (by decide) (by decide)]
  decide

-- At n = 13 the last admissible binomial lies on the diagonal: choose 2 2 = 1.
example : schreierParentB 2 2 13 = 8 := by
  rw [schreierParentB_eq_sum_choose (s := 2) (p := 2) (n := 13) (by decide) (by decide) (by decide)]
  decide

-- For s = p = 1 the first window starts at 1 and the sequence is Fibonacci.
example : schreierParentB 1 1 1 = 1 ∧ schreierParentB 1 1 8 = 21 := by
  constructor <;> rw [schreierParentB_eq_sum_choose (by decide) (by decide) (by decide)] <;> decide

-- Independent evaluations of the recursive model distinguish s(p-1) from p(s-1).
example : schreierParentB 2 3 4 = 0 ∧ schreierParentB 3 2 4 = 1 := by decide +kernel

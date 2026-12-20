/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.LeonardoPTilingsIncompleteLucasLeonardoPSucc

/-!
# Tests for the incomplete Lucas–Leonardo recurrence
-/

open MetaMathlibExt

-- The order-two summands are nonzero at both consecutive indices.
example : incompleteLucasLeonardoP 2 8 2 = 61 := by
  rw [incompleteLucasLeonardoP_succ 2 8 1 (by decide) (by decide) (by decide)]
  norm_num [incompleteLucasLeonardoP, Finset.sum_range_succ, Nat.choose_succ_succ]

-- Only the larger of the consecutive indices supports the order-two summand.
example : incompleteLucasLeonardoP 2 6 2 = 28 := by
  rw [incompleteLucasLeonardoP_succ 2 6 1 (by decide) (by decide) (by decide)]
  norm_num [incompleteLucasLeonardoP, Finset.sum_range_succ, Nat.choose_succ_succ]

-- At the first admissible index and maximal cutoff, the order-two denominators vanish.
example : incompleteLucasLeonardoP 2 4 2 = 13 := by
  rw [incompleteLucasLeonardoP_succ 2 4 1 (by decide) (by decide) (by decide)]
  norm_num [incompleteLucasLeonardoP, Finset.sum_range_succ, Nat.choose_succ_succ]

-- The delayed term at order zero is the initial value of the incomplete sum.
example : incompleteLucasLeonardoP 2 4 1 = 13 := by
  rw [incompleteLucasLeonardoP_succ 2 4 0 (by decide) (by decide) (by decide)]
  norm_num [incompleteLucasLeonardoP, Finset.sum_range_succ, Nat.choose_succ_succ]

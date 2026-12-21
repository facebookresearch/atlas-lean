/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NoncrossingBlockSingletonCounts
import Mathlib.Tactic.NormNum

/-! # Checking the block and singleton parameters separately -/

open MetaMathlibExt

-- The two exceptions really do have count one, not zero as the extended binomial gives.
example : noncrossingBlockSingletonCount 0 0 0 = 1 ∧
    noncrossingBlockSingletonCount 1 1 1 = 1 := by decide

-- Direct enumeration of genuine partitions: a singleton can be placed anywhere around a pair.
example : noncrossingBlockSingletonCount 3 2 1 = 3 ∧
    noncrossingBlockSingletonCount 3 2 0 = 0 := by decide +kernel

-- Six points with two nonsingleton blocks: the sizes may be 2+4, 3+3, or 4+2.
example : (noncrossingBlockSingletonCount 6 2 0 : ℚ) = 9 := by
  have h := (noncrossingBlockSingletonCount_formulas 6 2).1 (by decide)
  norm_num [zeroExtendedChoose, Nat.choose] at h ⊢
  exact h

-- Five points with one singleton and two pairs: five choices times two uncrossed pairings.
example : noncrossingBlockSingletonCount 5 3 1 = 10 := by
  have h := (noncrossingBlockSingletonCount_formulas 5 3).2 (by decide)
  norm_num [zeroExtendedChoose, Nat.choose] at h ⊢
  exact h

-- More blocks than points; the rational denominator is zero at this index.
example : (noncrossingBlockSingletonCount 2 3 0 : ℚ) = 0 := by
  have h := (noncrossingBlockSingletonCount_formulas 2 3).1 (by decide)
  norm_num [zeroExtendedChoose] at h ⊢
  exact h

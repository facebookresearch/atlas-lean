/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.AperyZetaTwoSequences

/-!
# Tests for Apéry's sequences for ζ(2)
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.AperyZetaTwoSequences

open MetaMathlibExt

/-- The denominators are the binomial-power numbers. -/
example (n : ℕ) : ((aperyZetaTwoSequences.1.1 n : ℕ+) : ℕ) = binomialPowerSeq 2 1 n :=
  (aperyZetaTwoSequences.2 n).1

/-- The first denominators are `b_0 = 1` and `b_1 = 3`. -/
example : ((aperyZetaTwoSequences.1.1 0 : ℕ+) : ℕ) = 1 := by
  rw [(aperyZetaTwoSequences.2 0).1]
  simp [binomialPowerSeq]

example : ((aperyZetaTwoSequences.1.1 1 : ℕ+) : ℕ) = 3 := by
  rw [(aperyZetaTwoSequences.2 1).1]
  simp [binomialPowerSeq, Finset.sum_range_succ]

/-- The first numerators are `a_0 = 0` and `a_1 = 5`, so `a_1 / b_1 = 5 / 3`. -/
example : aperyZetaTwoSequences.1.2 0 = 0 := by
  rw [(aperyZetaTwoSequences.2 0).2]
  simp

example : aperyZetaTwoSequences.1.2 1 = 5 := by
  rw [(aperyZetaTwoSequences.2 1).2]
  norm_num [Finset.sum_range_succ]

end MathlibExtTest.NumberTheory.AperyZetaTwoSequences

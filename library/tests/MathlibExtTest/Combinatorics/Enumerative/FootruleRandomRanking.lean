/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FootruleRandomRanking
import Mathlib.Tactic.NormNum

/-!
# Tests for the footrule of a uniformly random ranking

* $3$ items: the mean $8/3$ and the variance $20/9$.
* $4$ items: the mean $5$ and the variance $13/3$.
* $10$ items: the mean $33$ and the variance $253/5$.
* $1$ item: the variance is $0$, not the value $2/5$ of the formula; no item: the mean is $0$, not
  $-1/3$.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FootruleRandomRanking

open MetaMathlibExt MetaMathlibExt.FootruleRandomRanking
open scoped BigOperators

/-- $3$ items: the mean $8/3$ and the variance $20/9$. -/
example : 𝔼 π : Equiv.Perm (Fin 3), (spearmanFootrule π 1 : ℝ) = 8 / 3 ∧
    𝔼 π : Equiv.Perm (Fin 3), (spearmanFootrule π 1 : ℝ) ^ 2 -
      (𝔼 π : Equiv.Perm (Fin 3), (spearmanFootrule π 1 : ℝ)) ^ 2 = 20 / 9 := by
  refine ⟨?_, ?_⟩
  · rw [expect_spearmanFootrule (by norm_num)]; norm_num
  · rw [variance_spearmanFootrule (by norm_num)]; norm_num

/-- $4$ items: the mean $5$ and the variance $13/3$. -/
example : 𝔼 π : Equiv.Perm (Fin 4), (spearmanFootrule π 1 : ℝ) = 5 ∧
    𝔼 π : Equiv.Perm (Fin 4), (spearmanFootrule π 1 : ℝ) ^ 2 -
      (𝔼 π : Equiv.Perm (Fin 4), (spearmanFootrule π 1 : ℝ)) ^ 2 = 13 / 3 := by
  refine ⟨?_, ?_⟩
  · rw [expect_spearmanFootrule (by norm_num)]; norm_num
  · rw [variance_spearmanFootrule (by norm_num)]; norm_num

/-- $10$ items: the mean $33$ and the variance $253/5$. -/
example : 𝔼 π : Equiv.Perm (Fin 10), (spearmanFootrule π 1 : ℝ) = 33 ∧
    𝔼 π : Equiv.Perm (Fin 10), (spearmanFootrule π 1 : ℝ) ^ 2 -
      (𝔼 π : Equiv.Perm (Fin 10), (spearmanFootrule π 1 : ℝ)) ^ 2 = 253 / 5 := by
  refine ⟨?_, ?_⟩
  · rw [expect_spearmanFootrule (by norm_num)]; norm_num
  · rw [variance_spearmanFootrule (by norm_num)]; norm_num

/-- $1$ item: the footrule is $0$, so the variance is $0$ and not $(1 + 1)(2 + 7)/45 = 2/5$. -/
example : 𝔼 π : Equiv.Perm (Fin 1), (spearmanFootrule π 1 : ℝ) ^ 2 -
      (𝔼 π : Equiv.Perm (Fin 1), (spearmanFootrule π 1 : ℝ)) ^ 2 = 0 ∧
    ((1 : ℝ) + 1) * (2 * 1 ^ 2 + 7) / 45 = 2 / 5 := by
  have h : ∀ π : Equiv.Perm (Fin 1), spearmanFootrule π 1 = 0 := fun π => by
    simp [spearmanFootrule]
  simp [h]
  norm_num

/-- No item: the footrule is $0$, so the mean is $0$ and not $(0 - 1)/3 = -1/3$. -/
example : 𝔼 π : Equiv.Perm (Fin 0), (spearmanFootrule π 1 : ℝ) = 0 := by
  simp [spearmanFootrule]

end MathlibExtTest.Combinatorics.Enumerative.FootruleRandomRanking

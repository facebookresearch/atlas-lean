/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RankCorrelationRandomRanking
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for the rank correlations of a random ranking

* For $3$ items, Kendall's distance has mean $3/2$ and variance $11/12$.
* For $10$ items, Kendall's coefficient has variance $5/81$, with a standard deviation between
  $0.24$ and $0.25$; the threshold $0.5$ is between $2$ and $2.1$ standard deviations.
* For $10$ items, Spearman's coefficient has variance $1/9$, with standard deviation $1/3$; the
  threshold $0.5$ is $1.5$ standard deviations.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.RankCorrelationRandomRanking

open MetaMathlibExt MetaMathlibExt.RankCorrelationRandomRanking
open scoped BigOperators

/-- For $3$ items, Kendall's distance has mean $3/2$ and variance $11/12$. -/
example : 𝔼 π : Equiv.Perm (Fin 3), (kendallTau π 1 : ℝ) = 3 / 2 ∧
    𝔼 π : Equiv.Perm (Fin 3), (kendallTau π 1 : ℝ) ^ 2 -
      (𝔼 π : Equiv.Perm (Fin 3), (kendallTau π 1 : ℝ)) ^ 2 = 11 / 12 := by
  refine ⟨?_, ?_⟩
  · rw [(expect_kendallTau 3).1]
    norm_num
  · rw [(variance_kendallTau 3).1]
    norm_num

/-- For $10$ items, Kendall's coefficient has variance $5/81$, with a standard deviation between
$0.24$ and $0.25$; the threshold $0.5$ is between $2$ and $2.1$ standard deviations. -/
example : 𝔼 π : Equiv.Perm (Fin 10), (1 - 4 * (kendallTau π 1 : ℝ) / (10 * (10 - 1))) ^ 2 -
      (𝔼 π : Equiv.Perm (Fin 10), (1 - 4 * (kendallTau π 1 : ℝ) / (10 * (10 - 1)))) ^ 2 =
        5 / 81 ∧
    0.24 < √(5 / 81 : ℝ) ∧ √(5 / 81 : ℝ) < 0.25 ∧
    2 < 0.5 / √(5 / 81 : ℝ) ∧ 0.5 / √(5 / 81 : ℝ) < 2.1 := by
  have h := (variance_kendallTau 10).2 (by norm_num)
  push_cast at h
  have hpos : 0 < √(5 / 81 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlo : 0.24 < √(5 / 81 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : √(5 / 81 : ℝ) < 0.25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by rw [h]; norm_num, hlo, hhi, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    have hlo' : 0.5 / 2.1 < √(5 / 81 : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

/-- For $10$ items, Spearman's coefficient has variance $1/9$, with standard deviation $1/3$; the
threshold $0.5$ is $1.5$ standard deviations. -/
example : 𝔼 π : Equiv.Perm (Fin 10),
      (1 - 6 * (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) / (10 * (10 ^ 2 - 1))) ^ 2 -
      (𝔼 π : Equiv.Perm (Fin 10),
        (1 - 6 * (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) / (10 * (10 ^ 2 - 1)))) ^ 2 = 1 / 9 ∧
    √(1 / 9 : ℝ) = 1 / 3 ∧ 0.5 / √(1 / 9 : ℝ) = 1.5 := by
  have h := (variance_sum_sq 10).2 (by norm_num)
  push_cast at h
  have hs : √(1 / 9 : ℝ) = 1 / 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  refine ⟨by rw [h]; norm_num, hs, by rw [hs]; norm_num⟩

end MathlibExtTest.Combinatorics.Enumerative.RankCorrelationRandomRanking

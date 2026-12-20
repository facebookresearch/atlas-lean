/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MemoryOneCompetitiveStrategies
import Mathlib.Tactic.NormNum

/-!
# Tests for competitive and submissive memory-one strategies

With Axelrod's payoffs `T = 5`, `R = 3`, `P = 1`, `S = 0` and `δ = 2/3`: AllD and suspicious
Tit-for-Tat are competitive, Tit-for-Tat is not competitive but is submissive, and win-stay
lose-shift is not submissive, as `δ (1 - p_CD) + δ (1 - p_DC) = 4/3 > 1`. For `δ = 0`, where the
theorem does not apply, `(0, 0, 0, 1; 0)` is competitive although `p_DD = 1`.
-/

open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.MemoryOneCompetitiveStrategies

namespace DomainsTest.Biology.Ecology.MemoryOneCompetitiveStrategies

/-- AllD is competitive. -/
example : IsCompetitive 3 0 5 1 (2 / 3) (memoryOne ![0, 0, 0, 0] 0) := by
  have h := memoryOne_competitive_submissive (R := 3) (S := 0) (T := 5) (P := 1) (δ := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.1

/-- Suspicious Tit-for-Tat `(1, 0, 1, 0; 0)` is competitive. -/
example : IsCompetitive 3 0 5 1 (2 / 3) (memoryOne ![1, 0, 1, 0] 0) := by
  have h := memoryOne_competitive_submissive (R := 3) (S := 0) (T := 5) (P := 1) (δ := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.2.2.2.2.2.2

/-- Tit-for-Tat `(1, 0, 1, 0; 1)` cooperates first, so it is not competitive. -/
example : ¬IsCompetitive 3 0 5 1 (2 / 3) (memoryOne ![1, 0, 1, 0] 1) := fun hc => by
  have h := memoryOne_competitive_submissive (R := 3) (S := 0) (T := 5) (P := 1) (δ := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := (h.2.2.2.1 ![1, 0, 1, 0] 1 _ _ hc).1
  norm_num at this

/-- Tit-for-Tat is submissive: `δ (1 - p_CD) + δ (1 - p_DC) = 2/3 ≤ 1`. -/
example : IsSubmissive 3 0 5 1 (2 / 3) (memoryOne ![1, 0, 1, 0] 1) := by
  have h := memoryOne_competitive_submissive (R := 3) (S := 0) (T := 5) (P := 1) (δ := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1 : ℝ) = 1 ∧ (![1, 0, 1, 0] : Fin 4 → ℝ) 0 = 1 ∧
      2 / 3 * (1 - (![1, 0, 1, 0] : Fin 4 → ℝ) 1) + 2 / 3 * (1 - (![1, 0, 1, 0] : Fin 4 → ℝ) 2) ≤
        1 := ⟨rfl, rfl, by norm_num⟩
  exact ((h.2.2.1 _ _ _ _).out 1 3).2 h3

/-- Win-stay lose-shift `(1, 0, 0, 1; 1)` is not submissive:
`δ (1 - p_CD) + δ (1 - p_DC) = 4/3 > 1`. -/
example : ¬IsSubmissive 3 0 5 1 (2 / 3) (memoryOne ![1, 0, 0, 1] 1) := fun hs => by
  have h := memoryOne_competitive_submissive (R := 3) (S := 0) (T := 5) (P := 1) (δ := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1 : ℝ) = 1 ∧ (![1, 0, 0, 1] : Fin 4 → ℝ) 0 = 1 ∧
      2 / 3 * (1 - (![1, 0, 0, 1] : Fin 4 → ℝ) 1) + 2 / 3 * (1 - (![1, 0, 0, 1] : Fin 4 → ℝ) 2) ≤
        1 := ((h.2.2.1 ![1, 0, 0, 1] 1 _ _).out 1 3).1 hs
  have := h3.2.2
  norm_num at this

/-- A submissive memory-one strategy is nice; AllC is submissive and nice. -/
example : IsNice (memoryOne ![1, 1, 1, 1] 1) := by
  have h := memoryOne_competitive_submissive (R := 3) (S := 0) (T := 5) (P := 1) (δ := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1 : ℝ) = 1 ∧ (![1, 1, 1, 1] : Fin 4 → ℝ) 0 = 1 ∧
      2 / 3 * (1 - (![1, 1, 1, 1] : Fin 4 → ℝ) 1) + 2 / 3 * (1 - (![1, 1, 1, 1] : Fin 4 → ℝ) 2) ≤
        1 := ⟨rfl, rfl, by norm_num⟩
  exact h.2.2.2.2.1 _ _ _ _ (((h.2.2.1 _ _ _ _).out 1 3).2 h3)

/-- The bound `δ > 0` is needed: for `δ = 0` only the first round counts, and `(0, 0, 0, 1; 0)`,
which cooperates after mutual defection, is competitive although `p_DD = 1`. -/
example (R S T P : ℝ) (hST : S < T) :
    IsCompetitive R S T P 0 (memoryOne ![0, 0, 0, 1] 0) := by
  intro τ
  have hv : ∀ o, discountedDist (memoryOne ![0, 0, 0, 1] 0) τ 0 o =
      outcomeDist (memoryOne ![0, 0, 0, 1] 0) τ 0 o := by
    intro o
    rw [discountedDist_apply, sub_zero, one_mul,
      tsum_eq_single 0 fun t ht => by simp [zero_pow ht]]
    simp
  have h1 : outcomeDist (memoryOne ![0, 0, 0, 1] 0) τ 0 1 = 0 := by
    simp [outcomeDist, histProb_zero, stepProb, memoryOne_coop_zero]
  have h2 : 0 ≤ outcomeDist (memoryOne ![0, 0, 0, 1] 0) τ 0 2 := outcomeDist_nonneg _ _ 0 2
  simp only [dotProduct, Fin.sum_univ_four, hv, h1]
  simp only [WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.payoffX,
    WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.payoffY]
  simp
  nlinarith [mul_nonneg (sub_nonneg.2 hST.le) h2]

end DomainsTest.Biology.Ecology.MemoryOneCompetitiveStrategies

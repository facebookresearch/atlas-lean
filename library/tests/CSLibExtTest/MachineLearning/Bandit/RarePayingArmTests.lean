/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.RarePayingArm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for an arm that pays rarely

* The policy that never plays the rare arm has $R_A + R_B = T/2$ for every $\varepsilon$ and $T$.
* For $\varepsilon = 1/2$ and $T = 2$ the least value of $R_A + R_B$ is $3/4$, and the rule that
  plays the rare arm first, and again only if it paid, attains it.

The first example holds for every $\varepsilon$ and $T$, taken as variables; the second has no
hypothesis.
-/

namespace CSLibExtTest.MachineLearning.Bandit.RarePayingArm

open Finset Cslib.MachineLearning.Bandit.RarePayingArm

-- the counts of the policy that never plays the rare arm
private lemma counts_sure (ε : ℝ) : ∀ (n : ℕ) (h : List (Bool × ℝ)),
    sureCount ε (fun _ => false) n h = n ∧ rareCount (fun _ => false) n h = 0
  | 0, _ => by simp [sureCount, rareCount]
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := counts_sure ε n ((false, 1 / 2) :: h)
    simp only [sureCount, rareCount, Bool.false_eq_true, ↓reduceIte, h1, h2, Nat.cast_add,
      Nat.cast_one, and_true]
    ring

/-- The policy that never plays the rare arm has $R_A + R_B = T/2$. -/
example (ε : ℝ) (T : ℕ) : regretSum ε (fun _ => false) T = T / 2 := by
  obtain ⟨h1, h2⟩ := counts_sure ε T []
  simp [regretSum, h1, h2]

/-- For $\varepsilon = 1/2$ and $T = 2$ the least value of $R_A + R_B$ is $3/4$, attained by the
rule with $m = 1$. -/
example : IsLeast (Set.range fun π : List (Bool × ℝ) → Bool => regretSum (1 / 2) π 2) (3 / 4) ∧
    regretSum (1 / 2) (commitRule 1) 2 = 3 / 4 := by
  obtain ⟨hl, hc, -⟩ := isLeast_regretSum (ε := 1 / 2) (by norm_num) (by norm_num) 2
  have hv : (range (2 + 1)).inf' nonempty_range_add_one
      (fun m => (m + ((2 : ℕ) - (m : ℝ)) * (1 - 1 / 2 : ℝ) ^ m) / 2) = 3 / 4 := by
    refine le_antisymm ((inf'_le _ (mem_range.2 (by norm_num : 1 < 2 + 1))).trans ?_) ?_
    · norm_num
    · refine le_inf' _ _ fun m hm => ?_
      have : m < 3 := mem_range.1 hm
      interval_cases m <;> norm_num
  rw [hv] at hl
  refine ⟨hl, ?_⟩
  rw [hc 1 (by norm_num)]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.RarePayingArm

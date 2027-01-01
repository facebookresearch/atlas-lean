/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.PoolOrVote

/-!
# Average the scores or count the votes: examples

* One observation: the vote of its sign is the pooled rule.
* A constant rule that says "first" with probability `c ∈ [0, 1]` has average error `1/2`.
* Three observations with `Δ = σ = 1`: the pooled rule has average error `Φ(-√3)`, and the strict
  majority of positive signs is strictly worse.
* No observation: every rule has average error `1/2`, the value `Φ(0)` of the pooled rule.
-/

namespace MathlibExtTest.PoolOrVote

open MathlibExt.Probability.Statistics.PoolOrVote MeasureTheory ProbabilityTheory
open scoped NNReal

-- With one observation the vote of its sign is the pooled rule.
example : (fun x : Fin 1 → ℝ ↦ if decide (0 < x 0) = true then (1 : ℝ) else 0) =
    pooledRule 1 := by
  funext x
  simp [pooledRule]

-- A constant rule has average error `1/2`, whatever the law.
example (K : ℕ) (Δ : ℝ) (v : ℝ≥0) (c : ℝ) : averageError K Δ v (fun _ ↦ c) = 1 / 2 := by
  simp [averageError]

-- With three observations and `Δ = σ = 1`, the pooled rule has average error `Φ(-√3)`, and the
-- strict majority of positive signs has a strictly larger one.
example : averageError 3 1 1 (pooledRule 3) = (gaussianReal 0 1).real (Set.Iic (-√3)) ∧
    averageError 3 1 1 (pooledRule 3) < averageError 3 1 1
      (fun x ↦ if 3 < 2 * (Finset.univ.filter fun i ↦ 0 < x i).card then 1 else 0) := by
  refine ⟨?_, (vote_rules_worse (by norm_num) one_pos one_ne_zero).2⟩
  rw [(pooled_rule_optimal 3 one_pos one_ne_zero).2.1]
  norm_num

-- With three observations the pooled rule is wrong with probability `Φ(-√3)` in both cases.
example : (scoresLaw 3 1 1).real {x | ∑ i, x i ≤ 0} = (gaussianReal 0 1).real (Set.Iic (-√3)) ∧
    (scoresLaw 3 (-1) 1).real {x | 0 < ∑ i, x i} = (gaussianReal 0 1).real (Set.Iic (-√3)) := by
  obtain ⟨h₁, h₂, -⟩ := (pooled_rule_optimal 3 one_pos one_ne_zero).2.2 (by norm_num)
  norm_num at h₁ h₂
  exact ⟨h₁, h₂⟩

-- With no observation every rule has average error `1/2`, which is `Φ(0)`.
example (φ : (Fin 0 → ℝ) → ℝ) : averageError 0 1 1 φ = 1 / 2 ∧
    averageError 0 1 1 (pooledRule 0) = (gaussianReal 0 1).real (Set.Iic 0) := by
  have hconst : φ = fun _ ↦ φ Fin.elim0 := funext fun x ↦ by rw [Subsingleton.elim x Fin.elim0]
  refine ⟨?_, ?_⟩
  · rw [hconst]
    simp [averageError]
  · rw [(pooled_rule_optimal 0 one_pos one_ne_zero).2.1]
    norm_num

end MathlibExtTest.PoolOrVote

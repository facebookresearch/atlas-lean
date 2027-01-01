/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.UCRL2ConfidenceSets

/-!
# Tests for the confidence sets and extended value iteration of UCRL2

* On a history of two steps with two states and one action, from state $0$ to state $1$ with
  reward $1/2$ and back with reward $1$, the pair $(0, 0)$ has one visit, empirical reward $1/2$
  and empirical law $(0, 1)$.
* With two states, the law $(1/2, 1/2)$, the values $(0, 1)$ and $\beta = 1/2$, the inner maximum
  is $1/2 + (1/4) \cdot 1 = 3/4$.
* Every plausible MDP has rewards at most the largest plausible reward.

The third example assumes finite sets of states and actions.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.UCRL2ConfidenceSets

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.UCRL2

/-- The history from $0$ to $1$ with reward $1/2$ and back with reward $1$. -/
noncomputable def h2 : History (Fin 2) (Fin 1 × ℝ) 2 := ((0, ((0, 1 / 2), 1)), ((0, 1), 0))

/-- The pair $(0, 0)$ has one visit, empirical reward $1/2$ and empirical law $(0, 1)$. -/
example : visitCount 2 h2 0 0 = 1 ∧ empiricalReward 2 h2 0 0 = 1 / 2 ∧
    empiricalLaw 2 h2 0 0 1 = 1 ∧ empiricalLaw 2 h2 0 0 0 = 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;>
    simp [empiricalReward, empiricalLaw, h2, rewardSum, visitCount, transitionCount, History.last]

/-- The inner maximum for the law $(1/2, 1/2)$, the values $(0, 1)$ and $\beta = 1/2$ is $3/4$. -/
example : bestNext ![1 / 2, 1 / 2] ![0, 1] (1 / 2) = 3 / 4 := by
  have h := (bestNext_bounds (p := ![1 / 2, 1 / 2]) (fun s ↦ by fin_cases s <;> norm_num)
    (by simp; norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2) ![0, 1]).2 0 (by norm_num)
    (fun s _ ↦ by fin_cases s <;> simp)
  rw [h]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (![0, 1] : Fin 2 → ℝ) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun s _ ↦ by fin_cases s <;> simp)
      (Finset.le_sup' (![0, 1] : Fin 2 → ℝ) (Finset.mem_univ 1))
  rw [hsup]
  simp
  norm_num

/-- Every plausible MDP has rewards at most the largest plausible reward, for every history. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (δ : ℝ) (t : ℕ)
    (h : History S (A × ℝ) t) (M' : MDP S A ℝ) (hM' : M' ∈ plausibleMDPs δ t h) (s : S) (a : A) :
    M'.reward s a ≤ optimisticReward δ t h s a :=
  reward_le_optimisticReward hM' s a

end CSLibExtTest.Algorithms.Lean.MDP.UCRL2ConfidenceSets

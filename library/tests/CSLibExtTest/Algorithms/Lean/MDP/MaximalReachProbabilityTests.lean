/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MaximalReachProbability
import Mathlib.Tactic

/-! # Tests for the largest probability of reaching a goal

* Stay or go: from state $0$ the action "stay" stays at $0$ and the action "go" moves to the goal
  state $1$. The largest probability of reaching the goal from $0$ is $1$; the policy that stays
  at every step attains the maximum of the equation of reaching at state $0$, the only state
  outside the goal, but reaches the goal with probability $0$.
* One absorbing state and no goal: every constant $c$ solves the equation of reaching, and the
  largest probability of reaching the goal is $0$.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.Algorithms.Lean.MarkovDecision.MaximalReach

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.MaximalReach

-- state `0` with "stay" (`false`) and "go" (`true`), goal state `1`
private def M₁ : MDP (Fin 2) Bool ℝ where
  reward _ _ := 0
  prob s a y := if s = 0 ∧ a = false then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0)

private lemma M₁_stochastic : M₁.Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · simp only [M₁]; split_ifs <;> norm_num
  · simp only [M₁, Fin.sum_univ_two]; split_ifs <;> simp_all

private lemma sum_go (V : Fin 2 → ℝ) : ∑ y, M₁.prob 0 true y * V y = V 1 := by
  simp [M₁]

private lemma sum_stay (V : Fin 2 → ℝ) : ∑ y, M₁.prob 0 false y * V y = V 0 := by
  simp [M₁]

private lemma qValue_stay (V : Fin 2 → ℝ) : qValue (stopped M₁ {1}) 1 V 0 false = V 0 := by
  simp [qValue, stopped, M₁]

private lemma maxReach_M₁ : maxReach M₁ {1} 0 = 1 := by
  obtain ⟨h01, hG, hfix⟩ := maxReach_spec (M := M₁) (G := {1}) M₁_stochastic
  refine le_antisymm (h01 0).2 ?_
  rw [hfix 0 (by decide)]
  refine le_trans ?_ (le_sup' (fun a => ∑ y, M₁.prob 0 a y * maxReach M₁ {1} y) (mem_univ true))
  rw [sum_go, hG 1 (by simp)]

/-- From state $0$ the largest probability of reaching the goal is $1$, the policy that stays at
every step attains the maximum of the equation of reaching at state $0$, and it reaches the goal
with probability $0$. -/
example : maxReach M₁ {1} 0 = 1 ∧
    ∑ y, M₁.prob 0 false y * maxReach M₁ {1} y = maxReach M₁ {1} 0 ∧
    reach M₁ {1} (fun _ => false) 0 = 0 := by
  refine ⟨maxReach_M₁, sum_stay _, ?_⟩
  · have key : ∀ k, (policyBellman (stopped M₁ {1}) 1 fun _ => false)^[k]
        (fun x => if x ∈ ({1} : Finset (Fin 2)) then 1 else 0) 0 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change qValue (stopped M₁ {1}) 1 _ 0 false = 0
        rw [qValue_stay, ih]
    simp only [reach, key, ciSup_const]

-- one state and one action that stays
private def M₂ : MDP (Fin 1) Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

private lemma M₂_stochastic : M₂.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M₂]⟩

/-- With no goal, every constant solves the equation of reaching, while the largest probability of
reaching the goal is $0$. -/
example (c : ℝ) : (∀ s ∈ (∅ : Finset (Fin 1)), c = 1) ∧
    (∀ s ∉ (∅ : Finset (Fin 1)), c = univ.sup' univ_nonempty fun a => ∑ y, M₂.prob s a y * c) ∧
    maxReach M₂ ∅ 0 = 0 := by
  refine ⟨fun s hs => absurd hs (notMem_empty s), fun s _ => by simp [M₂], ?_⟩
  refine le_antisymm ?_ ((maxReach_spec (M := M₂) (G := ∅) M₂_stochastic).1 0).1
  exact maxReach_le M₂_stochastic (V := fun _ => 0) (fun _ => le_rfl)
    (fun s hs => absurd hs (notMem_empty s)) (fun s _ a => by simp) 0

end CSLibExtTest.Algorithms.Lean.MarkovDecision.MaximalReach

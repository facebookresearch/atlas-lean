/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DeterminizeAndReplan
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for determinize and replan

The examples take the road with flat tires with $n = 10$ risky moves and flat-tire probability
$q = 1/10$, where every replanning policy is in the goal after $10$ steps from the fork with
probability $(9/10)^{10} < 0.35$ and the safe road is there after $11$ steps with probability $1$,
the same road with $n = 7$ and $q = 1/2$, where every replanning policy is in the goal after $7$
steps with probability $1/128$, and a two-state process that moves to the goal with probability
$1/2$ at each step, where replanning is in the goal after $10$ steps with probability at least
$1 - 1/1024$. Every hypothesis is proved.
-/

open Set

namespace Cslib.Algorithms.Lean.MarkovDecision.DeterminizeAndReplan

open Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon

/-- On the road with flat tires with $10$ risky moves and flat-tire probability $1/10$, every
replanning policy is in the goal after $10$ steps from the fork with probability
$(9/10)^{10} < 0.35$, and the safe road with probability $1$ after $11$ steps. -/
example : (∀ π, IsReplanningPolicy (tireChain 10 (1 / 10)) {Sum.inr (Sum.inr true)} π →
      finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, (tireChain 10 (1 / 10)).prob⟩ 1
        (({Sum.inr (Sum.inr true)} : Set (TireState 10)).indicator fun _ => 1) (fun _ => π) 10
          (Sum.inl ⟨0, by norm_num⟩) < 0.35) ∧
    finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, (tireChain 10 (1 / 10)).prob⟩ 1
      (({Sum.inr (Sum.inr true)} : Set (TireState 10)).indicator fun _ => 1) (fun _ _ => false)
        11 (Sum.inl ⟨0, by norm_num⟩) = 1 := by
  obtain ⟨-, -, -, -, hrep, hsafe⟩ :=
    tireChain_replanning 10 (by norm_num) (1 / 10) (by norm_num) (by norm_num)
  refine ⟨fun π hπ => ?_, hsafe 11 le_rfl⟩
  rw [hrep π hπ 10 le_rfl]
  norm_num

/-- On the road with flat tires with $7$ risky moves and flat-tire probability $1/2$, every
replanning policy is in the goal after $7$ steps from the fork with probability $1/128$. -/
example : ∀ π, IsReplanningPolicy (tireChain 7 (1 / 2)) {Sum.inr (Sum.inr true)} π →
    finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, (tireChain 7 (1 / 2)).prob⟩ 1
      (({Sum.inr (Sum.inr true)} : Set (TireState 7)).indicator fun _ => 1) (fun _ => π) 7
        (Sum.inl ⟨0, by norm_num⟩) = 1 / 128 := by
  intro π hπ
  obtain ⟨-, -, -, -, hrep, -⟩ :=
    tireChain_replanning 7 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  rw [hrep π hπ 7 le_rfl]
  norm_num

-- A process on two states that moves from `false` to the goal `true` with probability `1/2`.
private noncomputable def coinMDP : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob s _ s' := if s = true then (if s' = true then 1 else 0) else 1 / 2

/-- On a process that moves to the goal with probability $1/2$ at each step and never leaves it,
replanning is in the goal after $10$ steps with probability at least $1 - 1/1024$. -/
example : ∀ s, 1 - 1 / 1024 ≤ finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, coinMDP.prob⟩ 1
    (({true} : Set Bool).indicator fun _ => 1) (fun _ _ => ()) 10 s := by
  have hM : coinMDP.Stochastic := by
    refine ⟨fun s a s' => ?_, fun s a => ?_⟩
    · simp only [coinMDP]
      split_ifs <;> norm_num
    · cases s <;> simp [coinMDP]
  have hG : ∀ s ∈ ({true} : Set Bool), ∀ a s', s' ∉ ({true} : Set Bool) →
      coinMDP.prob s a s' = 0 := by
    intro s hs a s' hs'
    rw [mem_singleton_iff] at hs hs'
    simp [coinMDP, hs, hs']
  have hgoal : ∀ k, true ∈ detReach coinMDP {true} k := by
    intro k
    cases k with
    | zero => exact mem_singleton _
    | succ k => exact Or.inl (mem_singleton _)
  have hpos : (0 : ℝ) < coinMDP.prob false () true := by norm_num [coinMDP]
  have hπ : IsReplanningPolicy coinMDP {true} (fun _ => ()) := by
    intro k s _ hs
    cases s
    · exact ⟨true, hgoal k, hpos⟩
    · exact absurd (mem_singleton _) hs
  have hD : ∀ s, s ∈ detReach coinMDP {true} 1 := by
    intro s
    cases s
    · exact Or.inr ⟨(), true, hpos, mem_singleton _⟩
    · exact Or.inl (mem_singleton _)
  have hp : ∀ s s', 0 < coinMDP.prob s ((fun _ => ()) s) s' →
      (1 / 2 : ℝ) ≤ coinMDP.prob s ((fun _ => ()) s) s' := by
    intro s s' h
    simp only [coinMDP] at h ⊢
    split_ifs at h ⊢ <;> first | exact absurd h (lt_irrefl 0) | norm_num
  intro s
  have h := (goalProb_tendsto_one coinMDP hM {true} hG (fun _ => ()) hπ 1 hD).1 (1 / 2)
    (by norm_num) hp 10 s
  norm_num at h ⊢
  exact h

end Cslib.Algorithms.Lean.MarkovDecision.DeterminizeAndReplan

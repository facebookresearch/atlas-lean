/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PlansFixedInAdvance
import Mathlib.Tactic.NormNum

/-!
# Tests for plans fixed in advance

* The matching process with the two actions of the type of Booleans, the discount $1$ and $3$
  steps: from a state $c$ the optimal value is $3$, the largest value of a plan is $7/4$, and the
  difference is $5/4$.
* The same process with $3$ steps: the plan that takes the action other than $c$ at every step is
  worth $0$ from $c$.
* The same process with the discount $0$ and $2$ steps: the optimal value and the largest value of
  a plan from $c$ are both $1$.
* With no step left, the optimal value of the matching process is $0$.
* With one action, some plan is worth at least the optimal value over $n$ steps.

The example with no step left assumes $\gamma \ge 0$. The last example assumes a process with
transition probabilities, rewards in $[0, 1]$ and $\gamma \ge 0$; every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PlansFixedInAdvance

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon
open Cslib.Algorithms.Lean.MarkovDecision.PlansFixedInAdvance

/-- With two actions, the discount $1$ and $3$ steps, the matching process has the optimal value
$3$ from a state $c$, the largest value of a plan from $c$ is $7/4$, and $3 = 7/4 + 5/4$. -/
example (c : Bool) :
    finiteHorizonValue (matchingMDP Bool) 1 3 (some c) = 3 ∧
      IsGreatest (Set.range fun a : ℕ → Bool =>
        finiteHorizonPolicyValue (matchingMDP Bool) 1 (fun j _ => a j) 3 (some c)) (7 / 4) ∧
      (3 : ℝ) = 7 / 4 + ∑ t ∈ range 3, (1 : ℝ) ^ t * (1 - ((Fintype.card Bool : ℝ)⁻¹) ^ t) := by
  obtain ⟨h1, h2⟩ := isGreatest_plan_matchingMDP Bool (γ := 1) (by norm_num) 3 c
  have hv : finiteHorizonValue (matchingMDP Bool) 1 3 (some c) = 3 := by
    rw [finiteHorizonValue_matchingMDP Bool (by norm_num)]
    norm_num [sum_range_succ]
  have hp : finiteHorizonValue (matchingMDP Bool) (1 / Fintype.card Bool) 3 (some c) = 7 / 4 := by
    rw [finiteHorizonValue_matchingMDP Bool (by norm_num)]
    norm_num [sum_range_succ]
  rw [hp] at h1
  refine ⟨hv, h1, ?_⟩
  norm_num [sum_range_succ]

/-- With two actions, the discount $1$ and $3$ steps, the plan of the matching process that takes
the action other than $c$ at every step is worth $0$ from the state $c$. -/
example (c : Bool) :
    finiteHorizonPolicyValue (matchingMDP Bool) 1 (fun _ _ => !c) 3 (some c) = 0 := by
  rw [finiteHorizonPolicyValue_matchingMDP Bool 1 (fun _ => !c) 3 c]
  cases c <;> simp

/-- With two actions, the discount $0$ and $2$ steps, the matching process has the optimal value
$1$ from a state $c$, and the largest value of a plan from $c$ is $1$ too. -/
example (c : Bool) :
    finiteHorizonValue (matchingMDP Bool) 0 2 (some c) = 1 ∧
      IsGreatest (Set.range fun a : ℕ → Bool =>
        finiteHorizonPolicyValue (matchingMDP Bool) 0 (fun j _ => a j) 2 (some c)) 1 := by
  obtain ⟨h1, -⟩ := isGreatest_plan_matchingMDP Bool (γ := 0) le_rfl 2 c
  rw [finiteHorizonValue_matchingMDP Bool (by norm_num)] at h1
  refine ⟨?_, ?_⟩
  · rw [finiteHorizonValue_matchingMDP Bool le_rfl]
    norm_num [sum_range_succ]
  · convert h1 using 1
    norm_num [sum_range_succ]

/-- With no step left, the optimal value of the matching process is $0$ from every state $c$, for
every discount $\gamma \ge 0$. -/
example {γ : ℝ} (hγ : 0 ≤ γ) (c : Bool) :
    finiteHorizonValue (matchingMDP Bool) γ 0 (some c) = 0 := by
  rw [finiteHorizonValue_matchingMDP Bool hγ]
  simp

/-- With one action, rewards in $[0, 1]$ and a discount $\gamma \ge 0$, some plan is worth at least
the optimal value over $n$ steps from every start state. -/
example {S : Type*} [Fintype S] {M : MDP S Unit ℝ} (hM : M.Stochastic)
    (hr0 : ∀ s a, 0 ≤ M.reward s a) (hr1 : ∀ s a, M.reward s a ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (n : ℕ) (s : S) :
    ∃ a : ℕ → Unit, finiteHorizonValue M γ n s ≤
      finiteHorizonPolicyValue M γ (fun j _ => a j) n s := by
  obtain ⟨a, ha⟩ := exists_plan_add_ge hM hr0 hr1 hγ n s
  refine ⟨a, ?_⟩
  simpa using ha

end CSLibExtTest.Algorithms.Lean.MDP.PlansFixedInAdvance

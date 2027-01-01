/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ReturnConditioning
import Mathlib.Tactic

/-!
# Return-conditioned imitation: tests

* A deterministic world with two states and two actions: the action `a` leads to the state `a`;
  the action `0` gives `1`, the action `1` gives `3` in the state `1` and `0` in the state `0`.
  With two steps from the state `0` and the uniform behaviour, the optimal return `3` has
  probability `1/4`, the optimal value is `3`, and the policy conditioned on the return `3` gets
  `3` with probability `1`.
* The world with one random step, `ε = 1/10` and the uniform behaviour: the conditioned policy
  takes the risky action and gets the return `1` with probability `1/10` and `0` with probability
  `9/10`, so `1/10` on average, while the optimal value is `1/2`. After the unlucky transition the
  target has probability `0` and the policy is the behaviour.
-/

namespace CSLibExtTest.MachineLearning.ReturnConditioningTests

open Finset Cslib.MachineLearning.ReturnConditioning Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon

/-! ### A deterministic world -/

-- The action `a` leads to the state `a`; the action `0` gives `1`, the action `1` gives `3` in the
-- state `1` and `0` in the state `0`.
private noncomputable def world : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if a = 0 then 1 else if s = 1 then 3 else 0
  prob _ a s' := if s' = a then 1 else 0

-- The uniform behaviour.
private noncomputable def unif : ℕ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2

private theorem returnProb_world : returnProb world unif 2 0 3 = 1 / 4 := by
  simp [returnProb, world, unif, Fin.sum_univ_two]
  norm_num

private theorem sup_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))

example : finiteHorizonValue world 1 2 0 = 3 := by
  have h1 : ∀ s, finiteHorizonValue world 1 1 s = if s = 1 then 3 else 1 := fun s ↦ by
    rw [finiteHorizonValue_succ, finiteHorizonValue_zero]
    simp only [bellman]
    rw [sup_two]
    fin_cases s <;> simp [qValue, world]
  rw [finiteHorizonValue_succ]
  simp only [bellman]
  rw [sup_two]
  simp only [qValue, one_mul, Fin.sum_univ_two, h1]
  norm_num [world]

example : (∀ w, condReturnProb world unif 2 0 3 w = if w = 3 then 1 else 0) ∧
    condValue world unif 2 0 3 = 3 :=
  (condReturnProb_of_deterministic world (fun _ a ↦ a) (fun _ _ _ ↦ rfl) unif 2 0).2.1 3
    (by rw [returnProb_world]; norm_num)

/-! ### The world with one random step -/

-- The uniform behaviour on the world with one random step.
private noncomputable def unif4 : ℕ → Fin 4 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2

example : condPolicy (riskyWorld (1 / 10)) unif4 1 0 1 1 = 1 ∧
    condReturnProb (riskyWorld (1 / 10)) unif4 2 0 1 1 = 1 / 10 ∧
    condReturnProb (riskyWorld (1 / 10)) unif4 2 0 1 0 = 9 / 10 ∧
    condValue (riskyWorld (1 / 10)) unif4 2 0 1 = 1 / 10 ∧
    finiteHorizonValue (riskyWorld (1 / 10)) 1 2 0 = 1 / 2 := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := condPolicy_riskyWorld (ε := 1 / 10) (by norm_num) (by norm_num)
    unif4 (fun _ _ ↦ by simp [unif4]) (by norm_num [unif4])
  exact ⟨h1, by rw [h2]; norm_num, by rw [h2]; norm_num, h3, h4⟩

-- After the unlucky transition the target `1` has probability `0`: the policy is the behaviour.
example (a : Fin 2) : returnProb (riskyWorld (1 / 10)) unif4 1 3 1 = 0 ∧
    condPolicy (riskyWorld (1 / 10)) unif4 0 3 1 a = 1 / 2 := by
  have h : returnProb (riskyWorld (1 / 10)) unif4 1 3 1 = 0 := by
    simp [returnProb, riskyWorld]
  exact ⟨h, by rw [condPolicy, ite_eq_left h, unif4]⟩

end CSLibExtTest.MachineLearning.ReturnConditioningTests

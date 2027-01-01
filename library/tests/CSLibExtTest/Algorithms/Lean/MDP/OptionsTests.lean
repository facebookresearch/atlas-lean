/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.Options
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for planning with options

* A corridor of four states `0, 1, 2, 3` with the goal `3`, which pays `1` per step; the action
  `true` moves one state to the right (the goal is absorbing), the action `false` stays; `γ = 1/2`.
  The optimal value is `(1/4, 1/2, 1, 2)`. From `W = (0, 0, 0, 2)`, value iteration needs three
  steps to reach it, while one step of the Bellman operator of the family made of the two one-step
  options and the option "walk to the goal" reaches it.
* When every option is a one-step option, one for each action, the Bellman operator of the family
  is the Bellman optimality operator.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.Options

open Cslib.Algorithms.Lean.MarkovDecision

/-- The maximum over two actions. -/
theorem sup'_bool (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => by cases a <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ _)) (Finset.le_sup' f (Finset.mem_univ _)))

/-- The maximum over three options. -/
theorem sup'_fin3 (f : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (f 2)) :=
  le_antisymm (Finset.sup'_le _ _ fun o _ => by fin_cases o <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ _))
      (max_le (Finset.le_sup' f (Finset.mem_univ _)) (Finset.le_sup' f (Finset.mem_univ _))))

/-! ### A corridor -/

/-- The state reached from `s` with the action `a`: one to the right for `true` (the goal `3` is
absorbing), the same state for `false`. -/
def next (s : Fin 4) (a : Bool) : Fin 4 := if a then (if s = 3 then 3 else s + 1) else s

/-- The corridor: the goal `3` pays `1` per step. -/
noncomputable def corridor : MDP (Fin 4) Bool ℝ :=
  ⟨fun s _ => if s = 3 then 1 else 0, fun s a y => if y = next s a then 1 else 0⟩

theorem corridor_stochastic : corridor.Stochastic :=
  ⟨fun s a y => by simp only [corridor]; split_ifs <;> norm_num,
    fun s a => by simp [corridor]⟩

/-- The optimal value of the corridor. -/
theorem optimalValue_corridor :
    optimalValue corridor (1 / 2) corridor_stochastic (by norm_num) (by norm_num) =
      ![1 / 4, 1 / 2, 1, 2] :=
  (eq_optimalValue_of_bellman_eq _ _ _ (funext fun s => by
    fin_cases s <;> norm_num [bellman, sup'_bool, qValue, corridor, next, Fin.sum_univ_four])).symm

/-- Value iteration from `(0, 0, 0, 2)` needs three steps. -/
theorem valueIteration_corridor :
    valueIteration corridor (1 / 2) 2 ![0, 0, 0, 2] = ![0, 1 / 2, 1, 2] ∧
    valueIteration corridor (1 / 2) 3 ![0, 0, 0, 2] = ![1 / 4, 1 / 2, 1, 2] := by
  have h1 : bellman corridor (1 / 2) ![0, 0, 0, 2] = ![0, 0, 1, 2] := funext fun s => by
    fin_cases s <;> norm_num [bellman, sup'_bool, qValue, corridor, next, Fin.sum_univ_four]
  have h2 : bellman corridor (1 / 2) ![0, 0, 1, 2] = ![0, 1 / 2, 1, 2] := funext fun s => by
    fin_cases s <;> norm_num [bellman, sup'_bool, qValue, corridor, next, Fin.sum_univ_four]
  have h3 : bellman corridor (1 / 2) ![0, 1 / 2, 1, 2] = ![1 / 4, 1 / 2, 1, 2] :=
    funext fun s => by
      fin_cases s <;> norm_num [bellman, sup'_bool, qValue, corridor, next, Fin.sum_univ_four]
  simp only [valueIteration, Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2,
    h3, and_self]

/-- The options: `0` and `1` are the one-step options of the actions `true` and `false`, and `2`
walks to the right and stops at the goal. -/
def optPolicy (o : Fin 3) (_ : Fin 4) : Bool := o ≠ 1

/-- The termination probabilities. -/
def optStop (o : Fin 3) (y : Fin 4) : ℝ := if o = 2 then (if y = 3 then 1 else 0) else 1

/-- The reward part of the models. -/
noncomputable def optReward (_ : Fin 3) (s : Fin 4) : ℝ := if s = 3 then 1 else 0

/-- The termination part of the models. -/
noncomputable def optStopModel (o : Fin 3) (s x : Fin 4) : ℝ :=
  if o = 2 then (if x = 3 then ![1 / 8, 1 / 4, 1 / 2, 1 / 2] s else 0)
  else 1 / 2 * corridor.prob s (optPolicy o s) x

theorem optStop_mem (o : Fin 3) (y : Fin 4) : 0 ≤ optStop o y ∧ optStop o y ≤ 1 := by
  unfold optStop; split_ifs <;> norm_num

theorem optReward_eq (o : Fin 3) (s : Fin 4) : optReward o s = corridor.reward s (optPolicy o s) +
    1 / 2 * ∑ y, corridor.prob s (optPolicy o s) y * (1 - optStop o y) * optReward o y := by
  fin_cases o <;> fin_cases s <;>
    norm_num [optReward, corridor, optPolicy, optStop, next, Fin.sum_univ_four]

theorem optStopModel_eq (o : Fin 3) (s x : Fin 4) : optStopModel o s x =
    1 / 2 * (corridor.prob s (optPolicy o s) x * optStop o x +
      ∑ y, corridor.prob s (optPolicy o s) y * (1 - optStop o y) * optStopModel o y x) := by
  fin_cases o <;> fin_cases s <;> fin_cases x <;>
    norm_num [optStopModel, corridor, optPolicy, optStop, next, Fin.sum_univ_four]

/-- One step of the Bellman operator of the options reaches the optimal value. -/
example :
    (fun s => Finset.univ.sup' Finset.univ_nonempty fun o =>
      optReward o s + ∑ x, optStopModel o s x * (![0, 0, 0, 2] : Fin 4 → ℝ) x) =
      optimalValue corridor (1 / 2) corridor_stochastic (by norm_num) (by norm_num) := by
  rw [optimalValue_corridor]
  funext s
  fin_cases s <;> norm_num [sup'_fin3, optReward, optStopModel, corridor, optPolicy, next,
    Fin.sum_univ_four]

/-- The one-step options of both actions are in the family. -/
theorem oneStep_available : ∀ s a, ∃ o, (∀ y, optStop o y = 1) ∧ optPolicy o s = a := by
  intro s a
  cases a
  · exact ⟨1, fun y => by simp [optStop], by simp [optPolicy]⟩
  · exact ⟨0, fun y => by simp [optStop], by simp [optPolicy]⟩

/-- So the first theorem applies: the fixed point of the Bellman operator of the options is the
optimal value `(1/4, 1/2, 1, 2)`. -/
example : ∃ VO : Fin 4 → ℝ, (fun s => Finset.univ.sup' Finset.univ_nonempty fun o =>
    optReward o s + ∑ x, optStopModel o s x * VO x) = VO ∧ VO = ![1 / 4, 1 / 2, 1, 2] := by
  obtain ⟨-, -, -, -, VO, hVO, -, -, -, heq⟩ :=
    (optionBellman_fixedPoint corridor_stochastic (γ := 1 / 2) (by norm_num) (by norm_num)
      optPolicy optStop optStop_mem).2.2 optReward optStopModel optReward_eq optStopModel_eq
  exact ⟨VO, hVO, (heq oneStep_available).trans optimalValue_corridor⟩

/-! ### One-step options only -/

/-- With one one-step option for each action, the Bellman operator of the options is the Bellman
optimality operator. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ) (γ : ℝ) :
    (∀ (a : A) s, M.reward s a = M.reward s a + γ * ∑ y, M.prob s a y * (1 - 1) * M.reward y a) ∧
    (∀ (a : A) s x, γ * M.prob s a x =
      γ * (M.prob s a x * 1 + ∑ y, M.prob s a y * (1 - 1) * (γ * M.prob y a x))) ∧
    (fun (V : S → ℝ) s => Finset.univ.sup' Finset.univ_nonempty fun a : A =>
      M.reward s a + ∑ x, γ * M.prob s a x * V x) = bellman M γ := by
  refine ⟨fun a s => by simp, fun a s x => by simp, ?_⟩
  funext V s
  simp only [bellman]
  congr 1
  funext a
  simp only [qValue, Finset.mul_sum, mul_assoc]

end CSLibExtTest.Algorithms.Lean.MDP.Options

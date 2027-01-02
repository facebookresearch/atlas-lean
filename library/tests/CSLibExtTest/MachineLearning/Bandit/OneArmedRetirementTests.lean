/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.OneArmedRetirement
import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for retiring in the one-armed bandit

* With one round, the optimal value is the larger of the pay of the known arm and the mean of the
  unknown arm.
* A tie: for an unknown arm that pays $10$ once and $0$ afterwards and a known arm that pays $1$,
  over two rounds the rule that plays the known arm first and the unknown arm second returns to
  the unknown arm, and its value $11$ is the optimal value, which the rule that plays the unknown
  arm first attains as well.
* With finitely many beliefs, the backward recursion is the finite-horizon value, with discount
  $1$, of the decision process whose states are the beliefs and whose two actions are the two arms.

The first example assumes that the weights are nonnegative and sum to $1$, the third that the
beliefs form a finite set with decidable equality; the second has no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.Bandit.OneArmed

open Finset Cslib.MachineLearning.Bandit.OneArmed
open Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon
open Cslib.Algorithms.Lean (MarkovDecision.MDP MarkovDecision.qValue MarkovDecision.bellman)

/-- With one round, the optimal value is the larger of the pay of the known arm and the mean of the
unknown arm. -/
example {B Y : Type} [Fintype Y] (M : UnknownArm B Y) (hq : ∀ β y, 0 ≤ M.prob β y)
    (hq1 : ∀ β, ∑ y, M.prob β y = 1) (c : ℝ) (β : B) :
    optimalValue M c 1 β = max c (M.mean β) := by
  rw [(optimalValue_eq_max M hq hq1 c 0 β).2.1]
  simp [optimalValue]

/-- A tie: the rule that plays the known arm first and the unknown arm second returns to the
unknown arm, and its value $11$ is the optimal value over two rounds; the rule that plays the
unknown arm first attains it as well. -/
example :
    let M : UnknownArm Bool Unit := ⟨fun β => if β then 10 else 0, fun _ _ => 1, fun _ _ => false⟩
    let knownFirst : Rule Unit 2 := .known (.unknown fun _ => .stop)
    let unknownFirst : Rule Unit 2 := .unknown fun _ => .known .stop
    ¬ knownFirst.NeverReturns ∧ unknownFirst.NeverReturns ∧
    value M 1 knownFirst true = 11 ∧ value M 1 unknownFirst true = 11 ∧
    optimalValue M 1 2 true = 11 := by
  intro M knownFirst unknownFirst
  refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro h
    cases h
  · norm_num [value, knownFirst, M]
  · norm_num [value, unknownFirst, M]
  · norm_num [optimalValue, M, max_def]

-- the decision process on finitely many beliefs: the known arm (`false`) pays `c` and keeps the
-- belief, the unknown arm (`true`) pays its mean and moves to the updated beliefs
private noncomputable def beliefProcess {B Y : Type} [Fintype Y] [DecidableEq B]
    (M : UnknownArm B Y) (c : ℝ) : MarkovDecision.MDP B Bool ℝ :=
  ⟨fun β a => if a then M.mean β else c,
    fun β a β' => if a then ∑ y, M.prob β y * (if M.update β y = β' then 1 else 0)
      else if β' = β then 1 else 0⟩

-- the largest of two values over the two actions
private lemma sup'_bool (f : Bool → ℝ) :
    (univ : Finset Bool).sup' univ_nonempty f = max (f false) (f true) := by
  apply le_antisymm
  · exact sup'_le _ _ fun b _ => by cases b <;> simp
  · exact max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _))

/-- With finitely many beliefs, the backward recursion is the finite-horizon value, with discount
$1$, of the decision process on beliefs. -/
example {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y] (M : UnknownArm B Y) (c : ℝ)
    (k : ℕ) : optimalValue M c k = finiteHorizonValue (beliefProcess M c) 1 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext β
    rw [finiteHorizonValue_succ, ← ih]
    have hk : MarkovDecision.qValue (beliefProcess M c) 1 (optimalValue M c k) β false =
        c + optimalValue M c k β := by
      simp [MarkovDecision.qValue, beliefProcess]
    have hu : MarkovDecision.qValue (beliefProcess M c) 1 (optimalValue M c k) β true =
        M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y) := by
      simp only [MarkovDecision.qValue, beliefProcess, ↓reduceIte, one_mul, sum_mul]
      rw [sum_comm]
      simp
    simp only [MarkovDecision.bellman, optimalValue]
    rw [sup'_bool, hk, hu]

end CSLibExtTest.MachineLearning.Bandit.OneArmed

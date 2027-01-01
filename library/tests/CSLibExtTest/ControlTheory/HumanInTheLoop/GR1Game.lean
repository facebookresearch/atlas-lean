/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.HumanInTheLoop.GR1Game

/-!
# Tests for the GR(1) game for advisory synthesis

Check the steps of a small game, a play won by the system, a finite maximal play, and
realizability of the specification without clauses.
-/

namespace Cslib.ControlTheory.HumanInTheLoop.GR1Spec.Tests

open Cslib.LTL Cslib.Games

/-- One input and one output variable. If the next input is true, the next output must be true,
and the output must be true infinitely often. -/
private def copy : GR1Spec Unit Unit where
  envInitial := .top
  envSteps := []
  envFairness := []
  sysInitial := .top
  sysSteps := [.not (.and (.atom (.inr (.inl ()))) (.not (.atom (.inr (.inr ())))))]
  sysFairness := [.atom (.inr ())]

-- A step to the valuation with both variables true is allowed.
example (s : Set Unit × Set Unit) : copy.Step s (Set.univ, Set.univ) := by
  simp [copy, Step, game, PropFormula.eval, trueVars]

-- A true next input with a false next output is not.
example (s : Set Unit × Set Unit) : ¬ copy.Step s (Set.univ, ∅) := by
  simp [copy, Step, game, PropFormula.eval, trueVars]

-- The constant play with both variables true is won by the system.
example : copy.SystemWins (fun _ => (Set.univ, Set.univ)) := by
  refine ⟨⟨by simp [copy, IsInitial, PropFormula.eval], fun _ => ?_⟩, fun _ j => ?_⟩
  · simp [copy, Step, game, PropFormula.eval, trueVars]
  · obtain ⟨_ | n, hj⟩ := j
    · exact Filter.Frequently.of_forall fun _ => by simp [copy, PropFormula.eval, trueVars]
    · simp [copy] at hj

/-- The same variables, with no system move at all. -/
private def stuck : GR1Spec Unit Unit where
  envInitial := .top
  envSteps := []
  envFairness := []
  sysInitial := .top
  sysSteps := [.not .top]
  sysFairness := []

-- The one-state sequence at the empty valuation is a finite maximal play.
private theorem stuck_isFinitePlay : stuck.IsFinitePlay 0 (fun _ => (∅, ∅)) :=
  ⟨by simp [stuck, IsInitial, PropFormula.eval], fun i hi => absurd hi (Nat.not_lt_zero i),
    fun t h => by simpa [stuck, game, PropFormula.eval] using h.2⟩

-- The system wins no finite maximal play, even with no fairness clause.
example : ¬ stuck.SystemWins (fun _ => (∅, ∅)) :=
  stuck.not_systemWins_of_isFinitePlay stuck_isFinitePlay

/-- No clauses and trivial initial conditions. -/
private def noClauses : GR1Spec Unit Unit := ⟨.top, [], [], .top, [], []⟩

-- Its formula holds on every word, so a one-state machine realizes it.
example : noClauses.Realizable := by
  refine ⟨Unit, inferInstance, ⟨fun _ _ => ((), ∅), ()⟩, fun x => ?_⟩
  show Word.Satisfies _ _
    (Formula.imp (.and .top (.and .top .top)) (.and .top (.and .top .top)))
  simp [Word.Satisfies.imp_iff, Word.Satisfies.and_iff, Word.Satisfies.top_iff]

end Cslib.ControlTheory.HumanInTheLoop.GR1Spec.Tests

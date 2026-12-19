/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationSatDecPolyManyOneRedConsecutiveBlockMinimization

/-! # Tests for SAT reducing to CONSECUTIVE BLOCK MINIMIZATION -/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

/-- The reduction is a polynomial-time map that preserves SAT membership on every bit string. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = consecutiveBlockMinimizationDec (f x) :=
  satDec_polyManyOneRed_consecutiveBlockMinimization

/-- A satisfiable formula is sent to a feasible instance and an unsatisfiable one to an
infeasible instance, by the same map. -/
example (x y : List Bool) (hx : Cslib.CookLevin.satDec x = true)
    (hy : Cslib.CookLevin.satDec y = false) :
    ∃ f : List Bool → List Bool, consecutiveBlockMinimizationDec (f x) = true ∧
      consecutiveBlockMinimizationDec (f y) = false := by
  obtain ⟨f, -, hf⟩ := satDec_polyManyOneRed_consecutiveBlockMinimization
  exact ⟨f, (hf x).symm.trans hx, (hf y).symm.trans hy⟩

/-- A well-formed instance: three columns, rows `101` and `011`, bound `2`. -/
example : WellFormed (3, [[true, false, true], [false, true, true]], 2) := by
  unfold WellFormed
  decide

/-- Swapping the last two columns gives rows `110` and `011`, with one block each. -/
example : ConsecutiveBlockMinimizationFeasible (3, [[true, false, true], [false, true, true]], 2) :=
  ⟨Equiv.swap 1 2, by decide⟩

/-- With bound `1` the instance is infeasible: each of the two rows has at least one block. -/
example :
    ¬ConsecutiveBlockMinimizationFeasible (3, [[true, false, true], [false, true, true]], 1) := by
  unfold ConsecutiveBlockMinimizationFeasible
  decide

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

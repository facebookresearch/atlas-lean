/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.TournamentFeedback
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A cyclic triple violates the closed-walk predicate even when the walk repeats a lap. -/

namespace TournamentFeedback.Tests

private abbrev cycle3 (a b : Fin 3) := b = a+1
private def walk : Fin 7 → Fin 3 := ![0,1,2,0,1,2,0]
example : SimpleGraph.IsDirectedCycle cycle3 5 walk := by
  refine ⟨rfl,?_⟩; intro i; fin_cases i <;> decide
example : Triangle cycle3 0 1 2 := by unfold Triangle; decide
example : ¬ AcyclicOn cycle3 Finset.univ := by
  intro no
  exact no 2 ![0,1,2,0] ⟨rfl,by intro i; fin_cases i <;> decide⟩ (by simp)

end TournamentFeedback.Tests

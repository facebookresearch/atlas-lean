/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.TreeSuppression
import Mathlib.Combinatorics.SimpleGraph.Star
import Batteries.Tactic.Lint

/-! # Suppressing the middle vertex of a two-edge path -/

namespace SimpleGraph

private abbrev G := starGraph (1 : Fin 3)
private def P : Set (Fin 3) := {v | v ≠ 1}
private abbrev leftEnd : P := ⟨0, by change (0 : Fin 3) ≠ 1; decide⟩
private abbrev rightEnd : P := ⟨2, by change (2 : Fin 3) ≠ 1; decide⟩

-- Distinct leaves are not adjacent before suppression, but become neighbours after it.
example : ¬G.Adj leftEnd.val rightEnd.val ∧ (G.pathTrace P).Adj leftEnd rightEnd := by
  let p : G.Walk leftEnd.val rightEnd.val := .cons (v := 1) (by decide) (.cons (by decide) .nil)
  refine ⟨by decide, by decide, p, ?_, ?_⟩
  · rw [Walk.isPath_def]; decide +revert
  · simp [p, leftEnd, rightEnd, P]

example : (G.pathTrace P).IsTree := by
  apply (isTree_starGraph _).pathTrace P ⟨leftEnd.val, leftEnd.property⟩
  intro v hv
  have : v = 1 := by simpa [P] using hv
  subst v; decide

-- The same suppression and degree theorems are available for the original graph API.
example : G.suppressDegreeTwo.IsTree := (isTree_starGraph _).suppressDegreeTwo

example (v : {x : Fin 3 // (G.neighborSet x).ncard ≠ 2}) :
    (G.suppressDegreeTwo.neighborSet v).ncard = G.degree v.val := by
  rw [← G.ncard_neighborSet v.val]
  exact (isTree_starGraph _).ncard_neighborSet_suppressDegreeTwo v

-- No leaf exists in the singleton tree; its unique degree-zero vertex is retained.
example : (starGraph ()).suppressDegreeTwo.IsTree := (isTree_starGraph ()).suppressDegreeTwo

#print axioms suppressDegreeTwo_eq_pathTrace
#print axioms IsTree.suppressDegreeTwo
#print axioms IsTree.ncard_neighborSet_suppressDegreeTwo
#print axioms IsTree.pathTrace
#print axioms IsTree.exists_adj_same_side_pathTrace
#lint only unusedArguments in MathlibExt.Combinatorics.SimpleGraph.TreeSuppression

end SimpleGraph

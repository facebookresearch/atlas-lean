/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.TerminalComponent

/-! # Boundary cases for terminal components -/

namespace Digraph.TerminalComponentTest

private def towardTrue : Digraph Bool where Adj x y := x = false ∧ y = true

-- A singleton is strongly connected by the empty path but need not be terminal.
example : ¬ towardTrue.IsTerminalComponent {false} := by
  intro h
  have := h.2 false (Set.mem_singleton _) true ⟨rfl, rfl⟩
  exact Bool.noConfusion (Set.mem_singleton_iff.mp this)

-- The target of the edge is a singleton terminal component even without a loop.
example : towardTrue.IsTerminalComponent {true} := by
  apply (towardTrue.isTerminalComponent_iff _).2
  refine ⟨⟨true, rfl⟩, ?_⟩
  rintro _ rfl
  ext w
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨v, e, -⟩
    · rfl
    · exact Bool.noConfusion e.1
  · rintro rfl
    exact Relation.ReflTransGen.refl

example (G : Digraph (Fin 0)) : ¬ G.IsTerminalComponent ∅ :=
  fun h => Set.not_nonempty_empty ((G.isTerminalComponent_iff _).1 h).1

end Digraph.TerminalComponentTest

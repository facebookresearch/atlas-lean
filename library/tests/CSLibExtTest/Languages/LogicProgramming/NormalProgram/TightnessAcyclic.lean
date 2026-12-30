/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.TightnessAcyclic

/-! # Tests for tightness and acyclic positive dependencies -/

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.TightnessAcyclic

open Cslib.LogicProgramming Cslib.LogicProgramming.NormalProgram Cslib.Algorithms.Lean

/-- The rule `0 ← 1`. -/
private def forwardRule : GroundRule (Fin 2) := ⟨0, {1}, ∅⟩

/-- The rule `1 ← 0`. -/
private def backwardRule : GroundRule (Fin 2) := ⟨1, {0}, ∅⟩

/-- The positive dependency graph of `{0 ← 1}`: one edge, from `0` to `1`. -/
private def forwardGraph : DirectedAdjacency (Fin 2) where
  vertices := [0, 1]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency := fun a => if a = 0 then [1] else []

/-- The positive dependency graph of `{0 ← 1, 1 ← 0}`: edges in both directions. -/
private def loopGraph : DirectedAdjacency (Fin 2) where
  vertices := [0, 1]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency := fun a => if a = 0 then [1] else [0]

-- The program `{0 ← 1}` is tight, with level `1` for the atom `0` and level `0` for the atom `1`,
-- so its positive dependency graph is acyclic.
example : TopologicalSort.IsAcyclic forwardGraph :=
  (tightness_iff_isAcyclic {forwardRule} forwardGraph
      (by unfold DirectedAdjacency.Edge; decide)).1
    (((Wanted.tightness (Fin 2)).2 _).2 ⟨fun a => if a = 0 then 1 else 0, by decide⟩)

-- The program `{0 ← 1, 1 ← 0}` has the cycle `0 → 1 → 0`, so it is not tight.
example : ¬ (Wanted.tightness (Fin 2)).1 {forwardRule, backwardRule} := fun h =>
  (tightness_iff_isAcyclic _ loopGraph (by unfold DirectedAdjacency.Edge; decide)).1 h
    ⟨[0, 1], by unfold TopologicalSort.DirectedCycleIn DirectedAdjacency.Edge; decide⟩

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.TightnessAcyclic

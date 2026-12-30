/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! # Tests for the reduction to MAX CUT on unit disk graphs -/

namespace CSLibExtTest.Complexity.NPComplete.MaxCutUnitDiskGraphsHardness

open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs.Internal

/-- The public reduction theorem has the required type. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec maxCutUnitDiskGraphsDec :=
  satDec_polyManyOneRed_maxCutUnitDiskGraphs

/-- MAX CUT on unit disk graphs is NP-hard. -/
example : Cslib.Complexity.NPHard maxCutUnitDiskGraphsDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_maxCutUnitDiskGraphs

/-- Renumbering sends each endpoint to the number of endpoints below it, counted with multiplicity:
the new numbers are below twice the number of edges, and distinct endpoints get distinct numbers. -/
example : renum [(5, 100), (100, 7)] = [(0, 2), (2, 1)] := by decide

/-- Endpoints are counted with multiplicity, so gaps can remain. -/
example : renum [(0, 1), (0, 2)] = [(0, 2), (0, 3)] := by decide

-- A single edge on two vertices meets the conditions of the drawing.
private theorem src_edge : Src 2 [(0, 1)] := by
  refine ⟨by simp, by simp, fun e he σ => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at he
  subst he
  cases σ <;> decide

/-- The drawing of the single edge `(0, 1)` is a well-formed instance. -/
example : WellFormed (target 2 [(0, 1)] 1) :=
  wellFormed_target src_edge Nat.one_pos

/-- With bound `1` the drawing is a yes-instance: the edge itself is cut. -/
example : MetaMathlibExt.Complexity.NPComplete.MaxCut.MaxCutFeasible
    (toMaxCut (target 2 [(0, 1)] 1)) := by
  rw [← target_feasible_iff src_edge]
  exact ⟨{0}, by simp, [(0, 1)], List.Sublist.refl _, by simp, by simp⟩

/-- With bound `2` the drawing is a no-instance: one edge has no cut of two edges. -/
example : ¬MetaMathlibExt.Complexity.NPComplete.MaxCut.MaxCutFeasible
    (toMaxCut (target 2 [(0, 1)] 2)) := by
  rw [← target_feasible_iff src_edge]
  rintro ⟨S, -, cut, hsub, hK, -⟩
  have := hsub.length_le
  simp only [List.length_singleton] at this hK
  omega

end CSLibExtTest.Complexity.NPComplete.MaxCutUnitDiskGraphsHardness

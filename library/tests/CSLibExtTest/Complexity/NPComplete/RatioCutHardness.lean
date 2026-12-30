/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RatioCutHardness

/-!
# Tests for the reduction to RATIO-CUT
-/

namespace CSLibExtTest.Complexity.NPComplete.RatioCutHardness

open MetaMathlibExt.Complexity.NPComplete.RatioCut

-- The reduction from SAT.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec ratioCutDec :=
  satDec_polyManyOneRed_ratioCut

-- A zero total gives the fixed feasible instance.
example : toRatioCut [0, 0] = yesInstance := by decide

example : WellFormed (toRatioCut [0, 0]) ∧ RatioCutFeasible (toRatioCut [0, 0]) :=
  (toRatioCut_correct [0, 0]).mp ⟨[], List.nil_sublist _, rfl⟩

-- An odd total gives the fixed malformed instance.
example : toRatioCut [1, 2] = noInstance := by decide

example : ¬WellFormed (toRatioCut [1, 2]) := fun h => Nat.lt_irrefl 0 h.2.2.2.2

-- A zero-weight item: `[0, 2, 2]` splits as `[2]` and `[0, 2]`. Item `1` with the hub `3` is a cut
-- of capacity `16` and demand `16`, so its ratio is `1`.
example : capacity (toRatioCut [0, 2, 2]) {1, 3} = 16 ∧
    demand (toRatioCut [0, 2, 2]) {1, 3} = 16 := by
  decide

example : RatioCutFeasible (toRatioCut [0, 2, 2]) :=
  ⟨{1, 3}, by decide, by decide, by decide⟩

-- Both hubs on one side: for `[1, 1]` the cut `{0, 2, 3}` has capacity `4` and demand `2`, so it
-- does not qualify.
example : capacity (toRatioCut [1, 1]) {0, 2, 3} = 4 ∧
    demand (toRatioCut [1, 1]) {0, 2, 3} = 2 := by
  decide

example : ¬capacity (toRatioCut [1, 1]) {0, 2, 3} ≤
    (toRatioCut [1, 1]).2.2.2 * demand (toRatioCut [1, 1]) {0, 2, 3} := by
  decide

-- Repeated weights still give a well-formed instance.
example : WellFormed (toRatioCut [2, 2]) := by
  unfold WellFormed
  decide

-- An unbalanced cut separating the hubs: for `[1, 3]` the cut `{0, 2}` has capacity `16` and
-- demand `14`, so it does not qualify.
example : capacity (toRatioCut [1, 3]) {0, 2} = 16 ∧
    demand (toRatioCut [1, 3]) {0, 2} = 14 := by
  decide

example : ¬capacity (toRatioCut [1, 3]) {0, 2} ≤
    (toRatioCut [1, 3]).2.2.2 * demand (toRatioCut [1, 3]) {0, 2} := by
  decide

-- `[1, 3]` has an even total but no balanced split, so no cut qualifies.
example : ¬RatioCutFeasible (toRatioCut [1, 3]) := by
  intro h
  obtain ⟨s, hs, hsum⟩ := (toRatioCut_correct [1, 3]).mpr ⟨wellFormed_mainInstance [1, 3], h⟩
  have key : ∀ t ∈ [1, 3].sublists, t.sum * 2 ≠ [1, 3].sum := by decide
  exact key s (List.mem_sublists.mpr hs) hsum

end CSLibExtTest.Complexity.NPComplete.RatioCutHardness

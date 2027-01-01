/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionHardness

/-! # Tests of the reduction to ROOTED DIRECTED PATH GRAPH COMPLETION -/

namespace MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

open MetaMathlibExt.BitstringEncoding
open MinimumLinearArrangement (MinimumLinearArrangementInstance)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    rootedDirectedPathGraphCompletionDec :=
  satDec_polyManyOneRed_rootedDirectedPathGraphCompletion

-- A cycle on four vertices has no chord, so it is not a rooted directed path graph.
example : ¬IsRootedDirectedPathGraph (SimpleGraph.cycleGraph 4) := fun h => by
  have := h.chord (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this
  decide

-- With no edges the gadget is empty, whatever the vertex count.
example : target (3, [], 5) = (0, [], 5) := by decide

-- One edge gives the clique {0, 1} and the four slots 2, 3, 4, 5, that is, (0, 0), (0, 1), (1, 0)
-- and (1, 1). The slots 3 and 4 are joined to both vertices.
example : target (2, [(0, 1)], 1) = (6, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)], 1) := by decide

-- Neither the binary vertex count nor the names of the endpoints matter.
example : target (1000000, [(999999, 5)], 1) = target (2, [(0, 1)], 1) := by decide

-- Repeated edges, reversed duplicates, loops and endpoints out of range give a malformed instance.
example : target (2, [(0, 1), (0, 1)], 1) = (0, [(0, 0)], 0) := by decide
example : target (2, [(0, 1), (1, 0)], 1) = (0, [(0, 0)], 0) := by decide
example : target (2, [(1, 1)], 1) = (0, [(0, 0)], 0) := by decide
example : target (2, [(0, 2)], 1) = (0, [(0, 0)], 0) := by decide

-- Two adjacent edges can be arranged with cost 2, but not with cost 1.
example : RootedDirectedPathGraphCompletionFeasible (target (3, [(0, 1), (1, 2)], 2)) := by
  refine ((target_correct (3, [(0, 1), (1, 2)], 2)).mp ⟨?_, [0, 1, 2], .refl _, by decide⟩).2
  unfold MinimumLinearArrangement.WellFormed
  decide

example : ¬(WellFormed (target (3, [(0, 1), (1, 2)], 1)) ∧
    RootedDirectedPathGraphCompletionFeasible (target (3, [(0, 1), (1, 2)], 1))) := by
  rw [← target_correct]
  rintro ⟨-, l, hl, hc⟩
  have h₁ : l.idxOf 1 ≠ l.idxOf 0 := fun h =>
    absurd ((List.idxOf_inj (hl.mem_iff.mpr (by simp))).mp h) (by decide)
  have h₂ : l.idxOf 1 ≠ l.idxOf 2 := fun h =>
    absurd ((List.idxOf_inj (hl.mem_iff.mpr (by simp))).mp h) (by decide)
  change Nat.dist (l.idxOf 0) (l.idxOf 1) + Nat.dist (l.idxOf 1) (l.idxOf 2) ≤ 1 at hc
  unfold Nat.dist at hc
  omega

-- A failed decode gives the same malformed instance.
example : reduce [] =
    bitEncode ((0, [(0, 0)], 0) : RootedDirectedPathGraphCompletionInstance) := by decide

-- The noncanonical vertex count [false] decodes to 2.
example : reduce (delimit [false] ++ bitEncode (([(0, 1)], 1) : List (ℕ × ℕ) × ℕ)) =
    bitEncode (target (2, [(0, 1)], 1)) := by
  have h : bitDecode (α := MinimumLinearArrangementInstance)
      (delimit [false] ++ bitEncode (([(0, 1)], 1) : List (ℕ × ℕ) × ℕ)) =
        some (2, [(0, 1)], 1) := by decide
  rw [reduce, h, Option.elim_some]

end MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespanMemNP

/-! # Tests for the open-shop certificate checks -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan

example : multipurposeOpenShopOutTreeReleaseMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopOutTreeReleaseMakespan_mem_NP

-- The second stage can run first. Two jobs can use different machines at the same time.
private def shop : Input := (2, [[0], [1]], [0, 0], [], 2)

example : accepts shop ((2, [0, 1]), (2, [0, 1]), [[1, 0], [0, 1]], [[0, 1], [0, 1]]) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp [environment, immediate, shop, List.getD]
  · unfold schedule
    decide

-- Both jobs request the same machine at time zero.
example : ¬ schedule shop [0, 1] [0, 1] [[0, 1], [0, 1]] [[0, 1], [0, 1]] := by
  unfold schedule
  decide

-- An index list of the right length must not skip a job by repeating another.
example : ¬ accepts shop ((2, [0, 0]), (2, [0, 1]), [[1, 0]], [[0, 1]]) := by
  intro h
  exact absurd h.1.2 (by decide)

-- The machine sets coincide even though the order and multiplicities differ.
example : ¬ environment (2, [[0, 1], [1, 0, 0]], [0], [], 2) [0] [0, 1] := by
  intro h
  have e := h.2.2.1 0 (by simp) 1 (by simp) (by decide)
  exact absurd e (by decide)

-- This fork has two immediate successors, not two immediate predecessors.
example : environment (1, [[0]], [0, 0, 0], [(0, 1), (0, 2)], 3) [0, 1, 2] [0] := by
  simp [environment, immediate]

example : ¬ environment (1, [[0]], [0, 0, 0], [(1, 0), (2, 0)], 3) [0, 1, 2] [0] := by
  simp [environment, immediate]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan

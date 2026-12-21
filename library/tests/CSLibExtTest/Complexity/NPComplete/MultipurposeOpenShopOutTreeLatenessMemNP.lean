/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessMemNP

/-! # Checks for the multipurpose open-shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

private abbrev shop : Inst := (2, [[0], [1]], [(1, 1)], [], (3, 1))

-- The second stage goes first; the first stage finishes exactly at the lateness bound.
example : Check shop ([0, 1, 2], [((0, 1), (0, 1), (2, 4)), ((0, 0), (1, 0), (3, 4))]) := by
  simp [Check, Pool, Valid, Parent, Each, Edge, Covers, Local, Compatible, List.getD]

-- Omitting the middle index would let a verifier overlook a stage.
example : ¬ Pool shop [0, 2] := by simp [Pool]

example : ¬ Covers shop ([0, 1, 2], [((0, 0), (1, 0), (3, 4))]) := by
  simp [Covers, Each]

-- An operation starting at the deadline fails even if the two sums are correct.
example : ¬ Local shop ((0, 0), (2, 0), (4, 4)) := by simp [Local, List.getD]

-- Distinct machine assignments do not permit simultaneous operations of one job.
example : ¬ Compatible shop ((0, 0), (0, 0), (2, 4)) ((0, 1), (0, 1), (2, 4)) := by
  simp [Compatible]

-- Two incomparable immediate predecessors, not merely two predecessors.
example : ¬ Valid (1, [[0]], [(1, 0), (2, 0), (3, 0)], [(0, 2), (1, 2)], (0, 0))
    [0, 1, 2, 3] := by
  intro hv
  have hu := hv.2.2.2.2.2.2.2
  simp [Each, Parent, Edge] at hu

example : multipurposeOpenShopOutTreeLatenessDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopOutTreeLateness_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

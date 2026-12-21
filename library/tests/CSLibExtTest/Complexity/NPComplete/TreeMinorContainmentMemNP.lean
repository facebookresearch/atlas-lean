/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP

/-! # Checks of the ranked certificates for tree minor containment -/

namespace MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment

example : treeMinorContainmentDec ∈ Cslib.Complexity.NP := treeMinorContainment_mem_NP

private def one : Rows := [(0, 0, [])]
private def two : Rows := [(0, 0, []), (1, 1, [false])]

-- Contract the only edge, with the larger of the two vertices listed first in the input.
example : Accepts (2, [(1, 0)], 1, []) (two, one, [(0, two)]) := by
  simp only [Accepts, TreeCheck, Ranked, Spans, Precedes, Joined, two, one,
    List.forall_mem_cons]
  simp

-- The two pattern labels cannot share a host vertex.
example : ¬ Accepts (2, [(0, 1)], 2, [(0, 1)]) (two, two, [(0, two), (1, one)]) := by
  intro h
  have hdis := (h.2.2.2.2 (0, two) (by simp) (1, one) (by simp)).1
  exact Nat.zero_ne_one (hdis (0, 0, []) (by simp [two]) (0, 0, []) (by simp [one]) rfl)

-- A gap in the vertex table must not pass even if the listed vertices are connected.
example : ¬ Spans [(0, 0, []), (2, 1, [true, true])] 3 := by
  simp [Spans, Precedes]

-- Two components with distinct local minima do not certify a connected branch.
example : ¬ Ranked 2 [] two := by
  simp [Ranked, Joined, two]

end MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment

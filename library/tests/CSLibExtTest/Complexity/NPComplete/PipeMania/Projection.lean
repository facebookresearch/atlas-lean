/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Projection

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open ExactCoverBy3Sets

/-- A single triple covering a three-element universe gives a feasible board. -/
example : PipeManiaFeasible (board 1 [[0, 1, 2]]) := by
  have hw : ExactCoverBy3Sets.WellFormed (1, [[0, 1, 2]]) := by
    unfold ExactCoverBy3Sets.WellFormed
    decide
  have hf : ExactCoverBy3SetsFeasible (1, [[0, 1, 2]]) := by
    refine ⟨[[0, 1, 2]], List.Sublist.refl _, fun x hx => ?_⟩
    refine ⟨[0, 1, 2], ⟨by simp, ?_⟩, fun _ h => List.mem_singleton.mp h.1⟩
    change x < 3 at hx
    simp
    omega
  obtain ⟨hc, s, hn, hs⟩ := (Switch.feasible_iff hw).mp hf
  exact feasible_of_single (by decide) hs (hs.card_eq hw hc hn)

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

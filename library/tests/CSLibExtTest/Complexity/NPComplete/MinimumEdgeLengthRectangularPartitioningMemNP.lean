/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningMemNP

/-!
# The rectangular partition verifier on noncanonical coordinates

The strings `[false]` and `[false, true]` both decode to two. A single cell with the shorter
spelling is allowed; listing the same cell again with the other spelling is not.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning

private def single : List Bool := delimit (delimit (delimit [false]))
private def repeated : List Bool :=
  delimit (delimit (delimit [false]) ++ delimit (delimit [false, true]))

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval single.length ∧ v (single, w)) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval repeated.length ∧ v (repeated, w) := by
  obtain ⟨p, v, hv, h⟩ := minimumEdgeLengthRectangularPartitioning_mem_NP
  refine ⟨p, v, hv, (h single).mp ?_, mt (h repeated).mpr ?_⟩
  · have hs : bitDecode (α := MinimumEdgeLengthRectangularPartitioningInstance) single =
        some ([(2, 0)], 0) := rfl
    simp only [minimumEdgeLengthRectangularPartitioningDec, hs, decide_eq_true_eq]
    refine ⟨⟨by decide, fun a b => by simp⟩, [(2, 0, 1, 1)], ⟨?_, by simp, by decide⟩, by decide⟩
    intro r hr c hc
    rw [List.mem_singleton.mp hr] at hc
    simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact List.mem_singleton.mpr (Prod.ext (by dsimp; omega) (by dsimp; omega))
  · have hr : bitDecode (α := MinimumEdgeLengthRectangularPartitioningInstance) repeated =
        some ([(2, 0), (2, 0)], 0) := rfl
    simp [minimumEdgeLengthRectangularPartitioningDec, hr, WellFormed]

end CSLibExtTest.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningMemNP

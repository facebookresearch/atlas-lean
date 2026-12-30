/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PerfectHPackingHardness

/-! # Tests for the reduction to perfect packing by a fixed graph -/

namespace CSLibExtTest.Complexity.NPComplete.PerfectHPackingHardness

open MetaMathlibExt.Complexity.NPComplete.PerfectHPacking
open Cslib.Complexity.Karp (edgeGraph)

-- A three-vertex path and an isolated vertex. The two edges have opposite orientations.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (perfectHPackingDec 4 [(0, 1), (2, 1)]) := by
  apply satDec_polyManyOneRed_perfectHPacking
  let G := edgeGraph 4 [(0, 1), (2, 1)]
  have h₀ : G.Adj 0 1 := ⟨by decide, .inl (by decide)⟩
  have h₂ : G.Adj 2 1 := ⟨by decide, .inl (by decide)⟩
  refine ⟨by decide, G.connectedComponentMk 1, ?_⟩
  have hs : ({0, 1, 2} : Set (Fin 4)) ⊆ (G.connectedComponentMk 1).supp := by
    intro x hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    rcases hx with rfl | rfl | h
    · exact h₀.reachable
    · exact SimpleGraph.Reachable.refl _
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ h₂.reachable
  exact le_trans (by simp) (Set.ncard_le_ncard hs)

-- Two triples with two possible dummy groups each. One group per selected row is used.
example : rows 2 2 [[0, 1, 2], [3, 4, 5]] =
    [[0, 1, 2, 6, 7], [0, 1, 2, 8, 9], [3, 4, 5, 6, 7], [3, 4, 5, 8, 9]] := by decide

-- A component of size six with side sizes four and two needs three slots per row.
-- Two rows and one selected triple give six slot copies and two residual copies.
example : num 3 4 2 1 2 = 8 := by decide

end CSLibExtTest.Complexity.NPComplete.PerfectHPackingHardness

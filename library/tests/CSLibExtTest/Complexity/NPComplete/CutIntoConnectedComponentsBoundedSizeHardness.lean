/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeHardness

/-!
# Tests for the reduction to two connected parts
-/

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

open Cslib.Complexity.Karp

-- With no old vertices, the two hubs still have one leaf each.
example : target 0 0 [] = (4, [(0, 1), (2, 3)], 2) := by decide

-- The original edge needs one selected endpoint, not two.
example : CutIntoConnectedComponentsBoundedSizeFeasible (target 2 1 [(0, 1)]) := by
  rw [feasible_iff (by simp [Ordered])]
  exact ⟨{0}, by simp, by simp, by simp⟩

example : ¬ CutIntoConnectedComponentsBoundedSizeFeasible (target 2 0 [(0, 1)]) := by
  rw [feasible_iff (by simp [Ordered])]
  rintro ⟨s, _, hc, hs⟩
  rw [Finset.card_eq_zero.mp hc] at hs
  simpa using hs (0, 1) (by simp)

-- A missing adjacency bit gives the fallback, as does an incomplete unary header.
example : convert (encodeKG 1 2 []) = target 0 1 [] := by decide
example : convert [true] = target 0 1 [] := by decide

-- A valid encoding with an oversized budget must not be rounded down.
example : convert (encodeKG 3 2 [true]) = target 2 3 [(0, 1)] := by decide

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec cutIntoConnectedComponentsBoundedSizeDec :=
  satDec_polyManyOneRed_cutIntoConnectedComponentsBoundedSize

end MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

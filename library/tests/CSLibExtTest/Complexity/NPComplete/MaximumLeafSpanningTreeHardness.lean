/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The bound map and NP-hardness of MAXIMUM LEAF SPANNING TREE
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete MaximumLeafSpanningTree
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec maximumLeafSpanningTreeDec :=
  satDec_polyManyOneRed_maximumLeafSpanningTree

example : NPHard maximumLeafSpanningTreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_maximumLeafSpanningTree

-- A bound `k ≥ 1` on the dominating set becomes the bound `n - k` on the leaves.
example : toLeafInstance (5, [(0, 1), (1, 2)], 1) = (5, [(0, 1), (1, 2)], 4) := rfl

-- The bound `0` gives the instance with no vertices, which is malformed.
example : toLeafInstance (3, [(0, 1)], 0) = (0, [], 0) := rfl

example : maximumLeafSpanningTreeDec
    (bitEncode ((0, [], 0) : MaximumLeafSpanningTreeInstance)) = false := by
  simp [maximumLeafSpanningTreeDec, WellFormed]

-- A string that decodes to no instance is sent to that malformed instance.
example : reduce [true] = bitEncode ((0, [], 0) : MaximumLeafSpanningTreeInstance) := rfl

-- One vertex and the bound `1`: the empty spanning tree with no leaves meets the bound `0`.
example : ConnectedDominatingSet.connectedDominatingSetDec
    (bitEncode ((1, [], 1) : ConnectedDominatingSet.ConnectedDominatingSetInstance)) = true := by
  rw [connectedDominatingSetDec_eq]
  simp only [toLeafInstance, one_ne_zero, ↓reduceIte, Nat.sub_self, maximumLeafSpanningTreeDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], [], List.Sublist.slnil, List.nodup_nil, rfl,
    ⟨fun x y => by rw [Subsingleton.elim x y]⟩, ∅, by simp, by simp⟩

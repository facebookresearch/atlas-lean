/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PathConstrainedNetworkFlow

/-! # Path amounts, conservation and conflicting routes -/

namespace MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

-- Neither of the two nontrivial paths goes all the way from source to sink.
private def segments : Input :=
  (1000000, [(3, 5, 7), (5, 8, 7)], 3, 8, [[3, 5], [5, 8], [5]], 2)

-- A path with no arcs makes no contribution, even with a large assigned amount.
private theorem accepted : valid segments (amounts [2, 2, 99]) := by
  simp [valid, segments, paths, balanced, incoming, outgoing, total, sink, source, need,
    pathFlow, Finset.sum_filter, Finset.sum_range_succ, amounts]

example : pathConstrainedNetworkFlowDec (bitEncode segments) = true := by
  have hw : WellFormed segments := by
    simp [segments, WellFormed, arcs, path_iff, steps]
  simp only [pathConstrainedNetworkFlowDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨hw, (feasible_iff hw).mpr ⟨_, accepted⟩⟩

-- The demand and capacities alone are not enough: one unit is lost at vertex 5.
example : ¬ valid segments (amounts [3, 2, 0]) := by
  intro h
  have hb := h.2.1 [5] (by simp [paths, segments]) 5 (by simp)
  simp [balanced, incoming, outgoing, total, paths, segments, sink, source, amounts,
    Finset.sum_range_succ] at hb

-- The two paths use a common unit-capacity arc exactly when the pair bit is set.
example : pathFlow (transform (encodeKG 2 2 [true])) (amounts [1, 1]) 6 7 = 2 := by
  unfold pathFlow
  decide

example : pathFlow (transform (encodeKG 2 2 [false])) (amounts [1, 1]) 6 7 = 0 := by
  unfold pathFlow
  decide

example : Cslib.Complexity.NPComplete pathConstrainedNetworkFlowDec :=
  pathConstrainedNetworkFlow_npComplete

end MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow
